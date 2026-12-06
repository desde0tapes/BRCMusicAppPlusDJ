using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading;
using BepInEx;
using BepInEx.Configuration;
using BepInEx.Logging;
using HarmonyLib;
using Reptile;
using UnityEngine;
using UnityEngine.Networking;
using UnityEngine.UI;

namespace BRCMusicAppPlus
{
    public enum AppScreenSizeMode
    {
        Default,
        Zoomed
    }

    [BepInPlugin(PLUGIN_GUID, PLUGIN_NAME, PLUGIN_VERSION)]
    public class Plugin : BaseUnityPlugin
    {
        public const string PLUGIN_GUID = "desdezerotapes.brcmusicappplus";
        public const string PLUGIN_NAME = "BRCMusicAppPlus";
        public const string PLUGIN_VERSION = "1.8.0";

        public static Plugin Instance { get; private set; }
        internal static ManualLogSource Log => Instance?.Logger;

        public string ModFolderPath => Path.GetDirectoryName(Info.Location);
        public string SkinFilePath => Path.Combine(Path.Combine(ModFolderPath, "Skins"), "NowPlayingSkin.png");

        // Config
        private ConfigEntry<string> _cfgSongsFolder;
        private ConfigEntry<int> _cfgMaxSongs;
        private ConfigEntry<bool> _cfgKeepOriginals;
        private ConfigEntry<bool> _cfgSubfolders;
        private ConfigEntry<bool> _cfgWatch;
        private ConfigEntry<int> _cfgMaxLoadedClips;
        private ConfigEntry<bool> _cfgStream;
        private ConfigEntry<bool> _cfgPrefetch;
        private ConfigEntry<KeyCode> _cfgReloadKey;
        private ConfigEntry<string> _cfgDefaultArtist;

        // Background playback
        private ConfigEntry<bool> _cfgPlayInBackground;

        // Phone font fallback
        private ConfigEntry<bool> _cfgPhoneFallback;
        private ConfigEntry<string> _cfgPhoneFallbackFiles;
        private readonly List<UnityEngine.Object> _fallbackAssets = new List<UnityEngine.Object>();
        private readonly HashSet<UnityEngine.Object> _patchedFonts = new HashSet<UnityEngine.Object>();
        private bool _fallbackBuilt;

        // Now Playing config
        private ConfigEntry<bool> _cfgNowPlaying;
        private ConfigEntry<bool> _cfgReselectKeepsPlaying;
        private ConfigEntry<bool> _cfgNpBackdrop;
        private ConfigEntry<AppScreenSizeMode> _cfgNpScreenSize;
        private ConfigEntry<bool> _cfgPreferSidecar;
        private ConfigEntry<string> _cfgFontNames;
        private ConfigEntry<int> _cfgVolume;
        private ConfigEntry<int> _cfgVolumeStep;

        // Song list artwork config
        private ConfigEntry<bool> _cfgListArt;
        private ConfigEntry<float> _cfgListArtScale;

        // Second deck config
        private ConfigEntry<bool> _cfgSecondDeck;
        private ConfigEntry<KeyCode> _cfgDeckToggleKey;
        private ConfigEntry<float> _cfgSecondDeckGap;
        private ConfigEntry<bool> _cfgSecondDeckSolid;
        private ConfigEntry<bool> _cfgSecondDeckUnclip;
        private ConfigEntry<int> _cfgVolumeB;

        private static readonly string[] SupportedExtensions =
            { ".aif", ".aiff", ".flac", ".it", ".mod", ".mp2", ".mp3", ".ogg", ".s3m", ".wav", ".xm" };

        // State
        internal class Entry
        {
            public string Path;
            public string Ext;
            public MusicTrack Track;
            public string Album = string.Empty;
            public string TagStamp;               // size + write time at last tag read
            public bool Loaded;
            public bool Loading;
            public bool Consumed;                 // the game already buffered/played the current clip
            public float ConsumedAt;
        }

        private readonly List<Entry> _entries = new List<Entry>();
        private readonly Dictionary<MusicTrack, Entry> _byTrack = new Dictionary<MusicTrack, Entry>();
        private readonly LinkedList<Entry> _loadedOrder = new LinkedList<Entry>(); // oldest first
        private AudioClip _placeholder;

        // The game's own tracks
        private List<MusicTrack> _vanilla = new List<MusicTrack>();

        // Replaced clips wait here before being destroyed
        private readonly List<KeyValuePair<AudioClip, float>> _graveyard = new List<KeyValuePair<AudioClip, float>>();
        private const float GraveyardSeconds = 60f;
        private const float DoubleCallWindow = 2f;

        private Harmony _harmony;
        private FileSystemWatcher _watcher;
        private volatile bool _dirty;
        private float _dirtyAt;

        // Now Playing state
        private const float NpReferenceWidth = 1080f;
        private const int MaxCoverCache = 24;

        private Type _musicAppType;                     // Reptile.Phone.AppMusicPlayer
        private Type _trackButtonType;                  // Reptile.Phone.MusicPlayerTrackButton
        private Component _npApp;
        private Transform _npParent;
        private GameObject _npRoot;
        private Image _npSolid;
        private RawImage _npSkin;
        private RectTransform _npArtFrame;
        private RawImage _npArt;
        private AspectRatioFitter _npFitter;
        private Text _npTitle;
        private Text _npArtist;
        private Text _npAlbum;
        private Text _npTime;
        private Text _npInfo;
        private Text _npVol;
        private bool _npVisible;
        private MusicTrack _npShown;
        private int _npLayoutKey = -1;
        private float _npScaleApplied = -1f;
        private long _npTimeKey = -1;

        private Texture2D _skinTexture;
        private bool _skinLoadAttempted;
        private Font _font;
        private Texture2D _coverPlaceholder;

        private readonly Dictionary<string, Texture2D> _coverCache = new Dictionary<string, Texture2D>(StringComparer.OrdinalIgnoreCase);
        private readonly HashSet<string> _coverNone = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        private readonly LinkedList<string> _coverOrder = new LinkedList<string>();

        private class HiddenInfo
        {
            public CanvasGroup Group;
            public float Alpha;
            public bool Added;
        }
        private readonly List<HiddenInfo> _hidden = new List<HiddenInfo>();

        // Selection tracking (only set during the phone's "right" press)
        private bool _selecting;
        private bool _rightBlocked;
        private bool _skipEnsure;               // play guard dropped the call, so nothing loads for it
        private MusicTrack _selectStartTrack;
        private MusicTrack _lastRequested;

        private bool _selectWasPlaying;
        private bool _rightPressPending;
        private bool _hasReleaseRight;
        private float _guardUntil;
        private const float ReselectGuardSeconds = 0.5f;

        // Pause / resume / rewind
        private MusicTrack _userPaused;
        private float _userPausedAt;
        private bool _pausedByPlayer;
        private readonly List<KeyValuePair<AudioSource, int>> _pausedSources = new List<KeyValuePair<AudioSource, int>>();
        private float _lastRightPressAt = -10f;
        private Coroutine _unpauseRoutine;
        private const float DoublePressSeconds = 0.35f;

        private bool ReselectGuardActive =>
            (_selecting || Time.unscaledTime < _guardUntil) && _selectWasPlaying && _cfgReselectKeepsPlaying.Value;

        // Playback position safety net
        private float _resumeTime = -1f;
        private int _resumeSamples;
        private string _resumeClipName;
        private Coroutine _resumeRoutine;

        // Volume state
        private class VolInfo
        {
            public float Base;   // volume the game wants
            public float Last;   // volume this mod last wrote
        }
        private int _volume = 100;
        private float _volPressAt;
        private float _volRepeatAt;
        private float _npVolUntil;
        private float _volScanAt;
        private readonly List<AudioSource> _musicSources = new List<AudioSource>();
        private readonly Dictionary<AudioSource, VolInfo> _volInfo = new Dictionary<AudioSource, VolInfo>();

        private FieldInfo _curIdxField;
        private bool _curIdxSearched;
        private FieldInfo _gameSrcField;        // MusicPlayer.audioSource

        // Song list artwork state
        private class ButtonArt
        {
            public GameObject Root;
            public RectTransform Rt;
            public RawImage Img;
            public Image Disc;
            public RectTransform DiscRt;
            public MusicTrack Track;
            public bool HasArt;
            public bool Hold;               // game's disc held at our smoothed angle
            public float Speed = 100f;
            public float Angle;
            public float Vel;
        }
        private readonly Dictionary<Component, ButtonArt> _buttonArt = new Dictionary<Component, ButtonArt>();
        private FieldInfo _btnDiscField;
        private FieldInfo _btnSpeedField;
        private FieldInfo _btnDefField;         // m_DiscSpritesDefault
        private FieldInfo _btnBlurField;        // m_DiscSpritesBlurred
        private PropertyInfo _btnContentProp;
        private bool _btnResolved;
        private bool _btnErrLogged;
        private float _btnPruneAt;
        private int _spinFrame = -1;
        private MusicTrack _spinTrack;

        // Game disc sprites captured from the track buttons for deck B
        private Sprite _vanillaDiscSprite;
        private Sprite[] _discDefault;          // [0] normal, [1] selected
        private Sprite[] _discBlurred;          // [0] normal, [1] selected (used while playing)
        private Color _vanillaDiscColor = Color.white;
        private float _lastDiscSpeed = 100f;    // m_DiscSpeed, degrees per second

        // Second deck (Deck B) state
        private const int BRowCount = 5;
        private static readonly Color32 BRowNormal = new Color32(24, 29, 34, 170);
        private static readonly Color32 BRowSelected = new Color32(46, 96, 160, 200);
        private static readonly Color32 BRowPlaying = new Color32(38, 112, 72, 180);

        private class BRow
        {
            public GameObject Root;
            public Image Bg;
            public RawImage Icon;
            public RectTransform IconRt;
            public AspectRatioFitter Fit;
            public Image Disc;                  // copy of the game's disc, for songs without artwork
            public RectTransform DiscRt;
            public Text Title;
            public Text Artist;
            public MusicTrack Track;
            public bool HasArt;
            public bool ShowDisc;
            public float Angle;
            public float Vel;
        }

        private struct ClipperState
        {
            public RectMask2D Mask;
            public Vector4 OriginalPadding;
        }

        private bool _appOpen;
        private Component _openApp;
        private int _appInactiveFrames;
        private bool _deckBInput;               // D-pad goes to deck B (false = deck A)

        private Component _bApp;
        private GameObject _bRoot;
        private RectTransform _bRootRect;
        private CanvasGroup _bGroup;
        private Image _bSolid;
        private RawImage _bSkin;
        private GameObject _bListRoot;
        private GameObject _bNpRoot;
        private Text _bHeader;
        private BRow[] _bRows;
        private RectTransform _bArtFrame;
        private RawImage _bArt;
        private AspectRatioFitter _bFitter;
        private Text _bTitle;
        private Text _bArtist;
        private Text _bAlbum;
        private Text _bTime;
        private Text _bInfo;
        private Text _bVol;
        private bool _bNpVisible;
        private MusicTrack _bShown;
        private int _bSel;
        private int _bScroll;
        private int _bListCountSeen = -1;
        private bool _bRowsDirty = true;
        private Sprite _bDiscSpriteUsed;
        private float _bLastOffset = float.NaN;
        private int _bLayoutKey = -1;
        private float _bScaleApplied = -1f;
        private float _bRepeatAt;
        private float _bVolUntil;
        private float _bLastRightAt = -10f;
        private long _bTimeKey = -1;
        private readonly List<MusicTrack> _bFallback = new List<MusicTrack>();

        // Deck B audio (own AudioSource)
        private AudioSource _bSource;
        private UnityEngine.Audio.AudioMixerGroup _musicMixerGroup;
        private MusicTrack _bTrack;
        private AudioClip _bClip;
        private bool _bClipOwned;
        private bool _bPaused;
        private float _bStartedAt;
        private int _bVolumeValue = 100;

        // Phone clipping mask widening
        private readonly List<ClipperState> _expandedClippers = new List<ClipperState>();
        private readonly Vector3[] _deckCorners = new Vector3[4];
        private readonly Vector3[] _maskCorners = new Vector3[4];
        private bool _clippersDiscovered;

        private bool DeckBActive =>
            _cfgSecondDeck != null && _cfgSecondDeck.Value && _cfgNowPlaying.Value
            && _appOpen && _deckBInput && _bRoot != null;

        private bool IsDeckBSource(AudioSource s)
        {
            return _bSource != null && s == _bSource;
        }

        // Awake
        private void Awake()
        {
            Instance = this;

            string defaultFolder = Path.Combine(Paths.PluginPath, "BRCMusicAppPlus", "Songs");

            _cfgSongsFolder = Config.Bind("Songs", "Songs Folder", defaultFolder,
                "Folder that holds your songs. Absolute path, or relative to the BepInEx plugins folder. " +
                "The folder is watched live: add/remove files while playing and the list updates.");
            _cfgMaxSongs = Config.Bind("Songs", "Max Songs", 100,
                new ConfigDescription("Maximum number of custom songs listed in the music app (alphabetical order).",
                    new AcceptableValueRange<int>(1, 1000)));
            _cfgSubfolders = Config.Bind("Songs", "Include Subfolders", true,
                "Also scan subfolders of the songs folder.");
            _cfgKeepOriginals = Config.Bind("Songs", "Keep Original Tracklist", true,
                "Keep the game's original tracks at the start of the list (custom songs are inserted after the first track).");
            _cfgDefaultArtist = Config.Bind("Songs", "Default Artist", "Custom",
                "Artist shown when the file has no artist tag (Contributing artists / Artist).");
            _cfgWatch = Config.Bind("Songs", "Watch Folder", true,
                "Automatically refresh the list when files in the songs folder change.");
            _cfgReloadKey = Config.Bind("Songs", "Reload Key", KeyCode.F7,
                "Manually rescan the songs folder.");

            _cfgMaxLoadedClips = Config.Bind("Performance", "Max Loaded Clips", 3,
                new ConfigDescription("How many decoded songs may sit in memory at once. Older ones are unloaded.",
                    new AcceptableValueRange<int>(2, 10)));
            _cfgPrefetch = Config.Bind("Performance", "Prefetch Next Track", true,
                "Load the next track in the background while the current one plays.");
            _cfgStream = Config.Bind("Performance", "Stream Audio", false,
                "Stream from disk instead of fully decoding (near-instant start, much less memory). " +
                "Disable if you hear glitches. Tracker formats (mod/s3m/it/xm) are always fully loaded.");

            // Now Playing
            _cfgNowPlaying = Config.Bind("Now Playing", "Enabled", true,
                "Open a Now Playing screen when you press D-pad right on a song in the phone's music app. " +
                "D-pad left goes back to the song list. On that screen D-pad right pauses/resumes the song, " +
                "and a double press of right rewinds it to the start. The elapsed time and the length of the song " +
                "(0:00 / 3:45) are shown below the album.");
            _cfgReselectKeepsPlaying = Config.Bind("Now Playing", "Reselect Keeps Playing", true,
                "Selecting the song that is already playing only opens the Now Playing screen, it does not restart the song.");
            _cfgPreferSidecar = Config.Bind("Now Playing", "Prefer Image File Over Embedded", false,
                "Cover art order. false: artwork embedded in the audio file first (mp3/flac/ogg), then a PNG/JPG with the same name " +
                "next to the song (song.mp3 + song.png), then cover/folder/front/album/artwork.png|jpg in the same folder. " +
                "true: the image files are checked before the embedded artwork.");
            _cfgNpBackdrop = Config.Bind("Now Playing", "Backdrop Enabled", false,
                "Show the backdrop overlay behind the Now Playing screen. When enabled, any PNG skin at " +
                "Skins/NowPlayingSkin.png inside the BRCMusicAppPlus plugin folder (recommended size 280x450) is stretched over the " +
                "phone app area and its transparent pixels stay transparent (the phone's own background shows through them); " +
                "if no PNG is present, a solid backdrop is shown instead. When disabled, the entire backdrop overlay is " +
                "hidden so the phone's own background shows through.");
            _cfgNpScreenSize = Config.Bind("Now Playing", "ScreenSizeMode", AppScreenSizeMode.Zoomed,
                "Artwork area width mode. Zoomed uses nearly the whole phone width; Default leaves wider margins around the artwork.");
            _cfgFontNames = Config.Bind("Now Playing", "Font Names",
                "Segoe UI,Yu Gothic UI,Meiryo UI,Malgun Gothic,Microsoft YaHei UI,Microsoft JhengHei UI,Arial Unicode MS,Noto Sans CJK JP,Arial",
                "Comma separated list of OS fonts used for the song title/artist text (first installed one wins). " +
                "Unity also falls back to other OS fonts for glyphs that are missing, so Japanese/Korean/Chinese names normally work. " +
                "Leave empty to use Unity's built-in Arial.");
            _cfgVolume = Config.Bind("Now Playing", "Music Volume", 100,
                new ConfigDescription("Music volume percentage. Change it with D-pad up/down on the Now Playing screen " +
                    "(saved when you leave the screen). 100 = the game's normal music volume.",
                    new AcceptableValueRange<int>(0, 100)));
            _cfgVolumeStep = Config.Bind("Now Playing", "Volume Step", 5,
                new ConfigDescription("Percent changed per D-pad up/down press on the Now Playing screen (holding repeats).",
                    new AcceptableValueRange<int>(1, 25)));
            _volume = Mathf.Clamp(_cfgVolume.Value, 0, 100);

            // Song List
            _cfgListArt = Config.Bind("Song List", "Artwork Replaces Disc", true,
                "Show the song's cover artwork instead of the disc in the phone's song list. The artwork keeps its colours, " +
                "spins smoothly while the song plays and slows down to a stop when it is paused or stopped. Songs without " +
                "artwork (and the game's own tracks) keep the game's original disc.");
            _cfgListArtScale = Config.Bind("Song List", "Artwork Scale", 0.86f,
                new ConfigDescription("Size of the artwork inside the disc area (1 = the full disc size). A little margin keeps the " +
                    "corners of the square artwork from looking cut off while it spins.",
                    new AcceptableValueRange<float>(0.5f, 1f)));

            // Second Deck
            _cfgSecondDeck = Config.Bind("Second Deck", "Enable Second Deck", true,
                "Add a second, independent deck (Deck B) to the right of the music app: its own song list, its own Now Playing screen " +
                "and its own audio, so two songs can play at the same time. The toggle key switches the D-pad between Deck A " +
                "(the normal music app) and Deck B. Needs the Now Playing screen to be enabled.");
            _cfgDeckToggleKey = Config.Bind("Second Deck", "Deck Toggle Key", KeyCode.Keypad8,
                "Switch D-pad control between Deck A and Deck B while the music app is open.");
            _cfgSecondDeckGap = Config.Bind("Second Deck", "Second Deck Gap X", 100f,
                "Extra horizontal space (Unity UI units) between Deck A and Deck B.");
            _cfgSecondDeckSolid = Config.Bind("Second Deck", "Second Deck Solid Backdrop", true,
                "Always draw a solid backdrop behind Deck B so its list and text do not float over nothing, even when " +
                "Backdrop Enabled is off. Never drawn while a skin PNG is showing.");
            _cfgSecondDeckUnclip = Config.Bind("Second Deck", "Unclip Phone Masks", true,
                "While the music app is open with the second deck enabled, widen the phone's RectMask2D clipping area to the right " +
                "just enough to include Deck B.");
            _cfgVolumeB = Config.Bind("Second Deck", "Second Deck Music Volume", 100,
                new ConfigDescription("Deck B volume percentage. Change it with D-pad up/down on Deck B's Now Playing screen " +
                    "(saved when you leave the screen).",
                    new AcceptableValueRange<int>(0, 100)));
            _bVolumeValue = Mathf.Clamp(_cfgVolumeB.Value, 0, 100);

            // Silent clip so nothing reads a null AudioClip before the real load
            _placeholder = AudioClip.Create("BMA_Placeholder", 1, 1, 44100, false);

            try { Directory.CreateDirectory(Path.Combine(ModFolderPath, "Skins")); }
            catch (Exception e) { Logger.LogWarning($"[BMA+] Could not create Skins folder: {e.Message}"); }

            _harmony = new Harmony(PLUGIN_GUID);

            // Phone Font
            _cfgPhoneFallback = Config.Bind("Phone Font", "Fallback Enabled", true,
                "Keep the phone's own font and draw only the characters it does not have (Japanese, Chinese, Korean, " +
                "Thai, Cyrillic and so on) with fonts installed on this PC, instead of squares.");
            _cfgPhoneFallbackFiles = Config.Bind("Phone Font", "Fallback Font Files",
                "segoeui.ttf,YuGothM.ttc,meiryo.ttc,msgothic.ttc,malgun.ttf,msyh.ttc,msjh.ttc,simsun.ttc,LeelawUI.ttf,seguisym.ttf,arialuni.ttf,arial.ttf",
                "Comma separated list of installed font file names used for missing characters, tried in this order. " +
                "Files that are not installed are skipped.");

            // Playback
            _cfgPlayInBackground = Config.Bind("Playback", "Play In Background", true,
                "Keep advancing to the next song while the game window is not focused (fixes a bug of the original game, " +
                "which only moves on after you return to the window).");
            if (_cfgPlayInBackground.Value) Application.runInBackground = true;

            ApplyPatches();

            ResolveFolder(out string folder);
            Directory.CreateDirectory(folder);
            Rescan();
            SetupWatcher(folder);

            Logger.LogInfo($"[BMA+] Loaded. {_entries.Count} song(s) listed, none decoded yet.");
        }

        private void OnDestroy()
        {
            try { _watcher?.Dispose(); } catch { }

            try
            {
                SaveVolume();
                RestoreVolumes();
                CloseNowPlaying();
                RestoreClipping();
                RestoreDiscs();
                DestroyDeckB();
                if (_npRoot != null) Destroy(_npRoot);
                if (_skinTexture != null) Destroy(_skinTexture);
                if (_coverPlaceholder != null) Destroy(_coverPlaceholder);
                if (_font != null && _font.dynamic) Destroy(_font);
                ClearCoverCache();
                RemovePhoneFontFallback();
            }
            catch { }

            _harmony?.UnpatchSelf();
        }

        private void Update()
        {
            // Phone input guards only live for the call that set them
            _selecting = false;
            _rightBlocked = false;
            _skipEnsure = false;

            if (_cfgReloadKey != null && Input.GetKeyDown(_cfgReloadKey.Value))
            {
                Rescan();
                InjectIntoQueue();
                Logger.LogInfo("[BMA+] Manual rescan done.");
            }

            // Debounce watcher events
            if (_dirty && Time.unscaledTime - _dirtyAt > 1.0f)
            {
                _dirty = false;
                Rescan();
                InjectIntoQueue();
                Logger.LogInfo("[BMA+] Songs folder changed, list refreshed.");
            }

            // Destroy retired clips after a while
            for (int i = _graveyard.Count - 1; i >= 0; i--)
            {
                var g = _graveyard[i];
                if (g.Key == null) { _graveyard.RemoveAt(i); continue; }
                if (Time.unscaledTime - g.Value > GraveyardSeconds)
                {
                    Destroy(g.Key);
                    _graveyard.RemoveAt(i);
                }
            }

            PruneButtonArt();
            UpdateUserPause();
            UpdateNowPlaying();

            try { UpdateDeckB(); }
            catch (Exception ex) { Logger.LogError($"[BMA+] UpdateDeckB: {ex}"); }
        }

        // Folder scan
        private string ResolveFolder(out string folder)
        {
            string p = _cfgSongsFolder.Value;
            if (string.IsNullOrWhiteSpace(p)) p = Path.Combine(Paths.PluginPath, "BRCMusicAppPlus", "Songs");
            if (!Path.IsPathRooted(p)) p = Path.Combine(Paths.PluginPath, p);
            folder = Path.GetFullPath(p);
            return folder;
        }

        private void SetupWatcher(string folder)
        {
            if (!_cfgWatch.Value) return;
            try
            {
                _watcher = new FileSystemWatcher(folder)
                {
                    IncludeSubdirectories = _cfgSubfolders.Value,
                    NotifyFilter = NotifyFilters.FileName | NotifyFilters.DirectoryName | NotifyFilters.LastWrite
                };
                FileSystemEventHandler h = (s, e) => { _dirtyAt = float.MaxValue; _dirty = false; MarkDirty(); };
                _watcher.Created += h;
                _watcher.Deleted += h;
                _watcher.Changed += h;
                _watcher.Renamed += (s, e) => MarkDirty();
                _watcher.EnableRaisingEvents = true;
            }
            catch (Exception e)
            {
                Logger.LogWarning($"[BMA+] Could not watch folder (use the reload key instead): {e.Message}");
            }
        }

        // Watcher thread only sets flags, Update does the work
        private int _dirtyTick;
        private void MarkDirty()
        {
            _dirtyTick = Environment.TickCount;
            _dirty = true;
            _dirtyAt = float.MaxValue;
            MainThreadStamp = true;
        }
        private volatile bool MainThreadStamp;

        private void LateUpdate()
        {
            // Debounce time is stamped here (Time.* is main thread only)
            if (MainThreadStamp)
            {
                MainThreadStamp = false;
                _dirtyAt = Time.unscaledTime;
            }

            try { ApplyVolume(); }
            catch (Exception ex) { Logger.LogError($"[BMA+] ApplyVolume: {ex.Message}"); }

            // Runs after the game's disc updates so they cannot snap the disc to 0
            try { ApplyVanillaDiscHold(); }
            catch (Exception ex) { Logger.LogError($"[BMA+] ApplyVanillaDiscHold: {ex.Message}"); }
        }

        private void Rescan()
        {
            ResolveFolder(out string folder);
            var found = new List<string>();
            try
            {
                if (Directory.Exists(folder))
                {
                    var opt = _cfgSubfolders.Value ? SearchOption.AllDirectories : SearchOption.TopDirectoryOnly;
                    found = Directory.EnumerateFiles(folder, "*", opt)
                        .Where(f => SupportedExtensions.Contains(Path.GetExtension(f).ToLowerInvariant()))
                        .OrderBy(f => Path.GetFileNameWithoutExtension(f), StringComparer.OrdinalIgnoreCase)
                        .Take(_cfgMaxSongs.Value)
                        .ToList();
                }
            }
            catch (Exception e)
            {
                Logger.LogError($"[BMA+] Scan failed: {e.Message}");
                return;
            }

            var old = _entries.ToDictionary(e => e.Path, StringComparer.OrdinalIgnoreCase);
            var next = new List<Entry>();
            foreach (string f in found)
            {
                if (old.TryGetValue(f, out Entry existing))
                {
                    RefreshTags(existing);
                    next.Add(existing);
                    old.Remove(f);
                    continue;
                }

                string ext = Path.GetExtension(f).ToLowerInvariant();
                var track = ScriptableObject.CreateInstance<MusicTrack>();
                track.AudioClip = _placeholder;
                var entry = new Entry { Path = f, Ext = ext, Track = track };
                RefreshTags(entry);
                _byTrack[track] = entry;
                next.Add(entry);
            }

            // Leftovers were removed from disk or fell out of the cap
            foreach (var gone in old.Values)
            {
                Unload(gone);
                RemoveFromQueue(gone.Track);
                DropCover(gone.Path);
                _byTrack.Remove(gone.Track);
                if (gone.Track != null && gone.Track == _bTrack) StopDeckB();
                if (gone.Track != null) Destroy(gone.Track);
            }

            _entries.Clear();
            _entries.AddRange(next);
            _bRowsDirty = true;
        }

        // Title, artist and album from the file tags; re-read only when size or write time changed
        private void RefreshTags(Entry e)
        {
            string stamp = FileStamp(e.Path);
            if (e.TagStamp == stamp) return;
            SongTags tags = TagReader.Read(e.Path);
            // Unreadable files (still copying) are retried on the next scan
            e.TagStamp = tags.ReadFailed ? null : stamp;
            string title = string.IsNullOrEmpty(tags.Title) ? Path.GetFileNameWithoutExtension(e.Path) : tags.Title;
            string artist = string.IsNullOrEmpty(tags.Artist) ? _cfgDefaultArtist.Value : tags.Artist;
            e.Track.name = title;
            e.Track.Title = title;
            e.Track.Artist = artist;
            e.Album = tags.Album ?? string.Empty;
            DropCover(e.Path);
            _npShown = null;
            _bShown = null;
            _bRowsDirty = true;
        }

        private static string FileStamp(string path)
        {
            try
            {
                var info = new FileInfo(path);
                return info.Length + "_" + info.LastWriteTimeUtc.Ticks;
            }
            catch { return "unknown"; }
        }

        // Queue injection
        private static MusicPlayer GetMusicPlayer()
        {
            // musicPlayer is typed as IMusicPlayer, cast to the concrete MusicPlayer
            try { return Core.Instance?.audioManager?.musicPlayer as MusicPlayer; }
            catch { return null; }
        }

        private static List<MusicTrack> GetTrackList(out MusicTrackQueue queue)
        {
            queue = null;
            var mp = GetMusicPlayer();
            if (mp == null) return null;
            queue = mp.musicTrackQueue;
            return queue?.currentMusicTracks;
        }

        private static bool ReadQueueInt(MusicTrackQueue q, string name, out int value)
        {
            value = -1;
            try
            {
                if (q == null) return false;
                FieldInfo f = AccessTools.Field(q.GetType(), name);
                if (f == null || f.FieldType != typeof(int)) return false;
                value = (int)f.GetValue(q);
                return true;
            }
            catch { return false; }
        }

        private static void WriteQueueInt(MusicTrackQueue q, string name, int value)
        {
            try
            {
                FieldInfo f = q != null ? AccessTools.Field(q.GetType(), name) : null;
                if (f != null && f.FieldType == typeof(int)) f.SetValue(q, value);
            }
            catch { }
        }

        // Points current/next indices at valid entries after the list was rebuilt
        private static void FixQueueIndices(MusicTrackQueue q, List<MusicTrack> list, MusicTrack prevCur, MusicTrack prevNext)
        {
            if (q == null || list == null) return;
            int count = list.Count;
            if (count == 0) return;
            int cur, nxt;
            bool hasCur = ReadQueueInt(q, "currentTrackIndex", out cur);
            bool hasNext = ReadQueueInt(q, "nextTrackIndex", out nxt);
            int newCur = cur;
            if (hasCur)
            {
                if (prevCur != null)
                {
                    int idx = list.IndexOf(prevCur);
                    newCur = idx >= 0 ? idx : 0;
                }
                else if (cur >= count)
                {
                    newCur = 0;
                }
                if (newCur != cur) WriteQueueInt(q, "currentTrackIndex", newCur);
            }

            if (hasNext)
            {
                int newNext = nxt;
                if (prevNext != null)
                {
                    int idx = list.IndexOf(prevNext);
                    newNext = idx >= 0 ? idx : (Math.Max(newCur, 0) + 1) % count;
                }
                else if (nxt >= count)
                {
                    newNext = (Math.Max(newCur, 0) + 1) % count;
                }
                if (newNext != nxt) WriteQueueInt(q, "nextTrackIndex", newNext);
            }
        }

        internal void InjectIntoQueue()
        {
            var list = GetTrackList(out MusicTrackQueue q);
            if (list == null) return;

            var vanilla = list.Where(t => t != null && !_byTrack.ContainsKey(t)).ToList();
            if (vanilla.Count > 0) _vanilla = new List<MusicTrack>(vanilla);
            else vanilla = _vanilla.Where(t => t != null).ToList();
            var customs = _entries.Select(e => e.Track).Where(t => t != null).ToList();

            var desired = new List<MusicTrack>();
            if (_cfgKeepOriginals.Value)
            {
                desired.AddRange(vanilla);
                int at = Math.Min(1, desired.Count);
                desired.InsertRange(at, customs);
            }
            else
            {
                desired.AddRange(customs);
                if (desired.Count == 0) desired.AddRange(vanilla);
            }

            if (desired.Count == 0) return;

            // Identical list: do nothing so a playing queue's indices never shift
            if (desired.Count == list.Count && desired.SequenceEqual(list)) return;

            MusicTrack prevCur = null, prevNext = null;
            int ci, ni;
            if (ReadQueueInt(q, "currentTrackIndex", out ci) && ci >= 0 && ci < list.Count) prevCur = list[ci];
            if (ReadQueueInt(q, "nextTrackIndex", out ni) && ni >= 0 && ni < list.Count) prevNext = list[ni];
            list.Clear();
            list.AddRange(desired);
            FixQueueIndices(q, list, prevCur, prevNext);
            _bRowsDirty = true;
            Logger.LogInfo($"[BMA+] Queue now has {list.Count} track(s) ({_entries.Count} custom).");
        }

        private void RemoveFromQueue(MusicTrack t)
        {
            var list = GetTrackList(out _);
            list?.Remove(t);
        }

        // Lazy audio loading
        private static void ParseTracksFromArgs(object[] args, object instance, List<Entry> result)
        {
            if (Instance == null || args == null) return;
            var list = GetTrackList(out _);
            foreach (object a in args)
            {
                if (a is MusicTrack t && Instance._byTrack.TryGetValue(t, out Entry e))
                    result.Add(e);
                else if (a is int i && list != null && i >= 0 && i < list.Count
                         && Instance._byTrack.TryGetValue(list[i], out Entry e2))
                    result.Add(e2);
            }
        }

        // Makes sure the track has a real clip now; consume = the game is about to buffer/play it.
        // A clip the game already consumed is never reused, a fresh one is loaded.
        internal void Ensure(Entry e, bool consume = false, object bufferInstance = null)
        {
            if (e == null) return;
            float now = Time.unscaledTime;
            if (e.Loaded)
            {
                bool secondUse = consume && e.Consumed && now - e.ConsumedAt > DoubleCallWindow;

                // Paused song and re-selected song keep their clip
                if (secondUse && _userPaused != null && e.Track == _userPaused) secondUse = false;
                if (secondUse && ReselectGuardActive && e.Track == _selectStartTrack) secondUse = false;
                if (!secondUse)
                {
                    if (consume && !e.Consumed) { e.Consumed = true; e.ConsumedAt = now; }
                    Touch(e);
                    return;
                }

                Logger.LogInfo($"[BMA+] '{e.Track.Title}' was already played, loading a fresh clip.");
                AudioClip oldClip = e.Track.AudioClip;
                PurgeStaleBufferEntries(bufferInstance, e, oldClip);
                Unload(e);
            }

            AudioClip clip = LoadClipBlocking(e);
            ApplyClip(e, clip);
            if (consume && e.Loaded)
            {
                e.Consumed = true;
                e.ConsumedAt = now;
            }
        }

        private void ApplyClip(Entry e, AudioClip clip)
        {
            if (clip == null) return;
            if (e.Loaded) { Destroy(clip); return; } // prefetcher won the race
            clip.name = e.Track.Title;
            e.Track.AudioClip = clip;
            e.Loaded = true;
            e.Consumed = false;
            Touch(e);
            Evict();
            Logger.LogInfo($"[BMA+] Loaded '{e.Track.Title}'");
        }

        // Removes leftover MusicPlayerBuffer data of a previous play so it rebuilds from the fresh clip
        private void PurgeStaleBufferEntries(object bufferInstance, Entry e, AudioClip oldClip)
        {
            try
            {
                if (bufferInstance == null || bufferInstance.GetType().Name != "MusicPlayerBuffer") return;
                int removed = 0;
                var fields = bufferInstance.GetType().GetFields(
                    BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic);
                foreach (var f in fields)
                {
                    var list = f.GetValue(bufferInstance) as IList;
                    if (list == null || list.IsFixedSize || list.IsReadOnly) continue;
                    for (int i = list.Count - 1; i >= 0; i--)
                    {
                        if (ItemReferences(list[i], e.Track, oldClip))
                        {
                            list.RemoveAt(i);
                            removed++;
                        }
                    }
                }

                if (removed > 0) Logger.LogInfo($"[BMA+] Removed {removed} stale buffer entr{(removed == 1 ? "y" : "ies")} for '{e.Track.Title}'.");
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Could not clean buffer: {ex.Message}");
            }
        }

        private static bool ItemReferences(object item, MusicTrack track, AudioClip clip)
        {
            if (item == null) return false;
            if (ReferenceEquals(item, track)) return false; // plain track lists are not buffer data
            foreach (var f in item.GetType().GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic))
            {
                object v;
                try { v = f.GetValue(item); } catch { continue; }
                if (v == null) continue;
                if (ReferenceEquals(v, track)) return true;
                if (clip != null && ReferenceEquals(v, clip)) return true;
            }
            return false;
        }

        private void Touch(Entry e)
        {
            if (e == null) return;
            _loadedOrder.Remove(e);
            if (e.Loaded) _loadedOrder.AddLast(e);
        }

        private void Evict()
        {
            var keep = new HashSet<MusicTrack>();
            var list = GetTrackList(out MusicTrackQueue q);
            if (list != null && q != null)
            {
                foreach (string field in new[] { "currentTrackIndex", "nextTrackIndex" })
                {
                    try
                    {
                        int idx = Traverse.Create(q).Field(field).GetValue<int>();
                        if (idx >= 0 && idx < list.Count) keep.Add(list[idx]);
                    }
                    catch { }
                }
            }

            var node = _loadedOrder.First;
            while (_loadedOrder.Count > _cfgMaxLoadedClips.Value && node != null)
            {
                var nxt = node.Next;
                if (!keep.Contains(node.Value.Track) && node != _loadedOrder.Last)
                {
                    Unload(node.Value);
                }
                node = nxt;
            }
        }

        private void Unload(Entry e)
        {
            if (e == null) return;
            _loadedOrder.Remove(e);
            if (!e.Loaded) return;
            var clip = e.Track != null ? e.Track.AudioClip : null;
            if (e.Track != null) e.Track.AudioClip = _placeholder;
            e.Loaded = false;
            e.Consumed = false;

            // The game's buffer may still reference it, destroy later
            if (clip != null && clip != _placeholder)
                _graveyard.Add(new KeyValuePair<AudioClip, float>(clip, Time.unscaledTime));
        }

        private AudioClip LoadClipBlocking(Entry e)
        {
            AudioClip clip = TryLoadBlocking(e, e.Path, out string error);
            if (clip != null) return clip;

            // Retry with a copy that has a plain file name
            string copy = MakeSafeCopy(e);
            if (copy != null)
            {
                Logger.LogWarning($"[BMA+] Direct load failed for '{e.Path}' ({error}), trying a safe-named copy.");
                clip = TryLoadBlocking(e, copy, out error);
                if (clip != null) return clip;
            }

            Logger.LogError($"[BMA+] Failed to load '{e.Path}': {error}");
            return null;
        }

        private AudioClip TryLoadBlocking(Entry e, string path, out string error)
        {
            error = null;
            try
            {
                using (var req = CreateRequest(e, path))
                {
                    var op = req.SendWebRequest();
                    while (!op.isDone) Thread.Sleep(1);
                    if (req.result != UnityWebRequest.Result.Success)
                    {
                        error = req.error;
                        return null;
                    }
                    AudioClip clip = DownloadHandlerAudioClip.GetContent(req);
                    if (clip == null) error = "no audio decoded";
                    return clip;
                }
            }
            catch (Exception ex)
            {
                error = ex.Message;
                return null;
            }
        }

        private IEnumerator PrefetchRoutine(Entry e)
        {
            if (e == null || e.Loaded || e.Loading) yield break;
            e.Loading = true;
            string path = e.Path;
            for (int attempt = 0; attempt < 2 && path != null; attempt++)
            {
                string error = null;
                using (var req = CreateRequest(e, path))
                {
                    yield return req.SendWebRequest();
                    if (req.result == UnityWebRequest.Result.Success)
                    {
                        AudioClip clip = null;
                        try { clip = DownloadHandlerAudioClip.GetContent(req); }
                        catch (Exception ex) { error = ex.Message; }
                        if (clip != null)
                        {
                            ApplyClip(e, clip);
                            break;
                        }
                    }
                    else error = req.error;
                }

                path = attempt == 0 ? MakeSafeCopy(e) : null;
                if (path == null) Logger.LogWarning($"[BMA+] Prefetch failed for '{e.Path}': {error}");
            }

            e.Loading = false;
        }

        private UnityWebRequest CreateRequest(Entry e, string path)
        {
            var req = UnityWebRequestMultimedia.GetAudioClip(ToFileUri(path), GetAudioType(e.Ext));
            if (req.downloadHandler is DownloadHandlerAudioClip h)
            {
                bool tracker = e.Ext == ".mod" || e.Ext == ".s3m" || e.Ext == ".it" || e.Ext == ".xm";
                h.streamAudio = _cfgStream.Value && !tracker;
            }
            return req;
        }

        // file:// address with every part percent-encoded (a bare "+" can be read as a space)
        private static string ToFileUri(string path)
        {
            string full = Path.GetFullPath(path).Replace('\\', '/');
            bool network = full.StartsWith("//", StringComparison.Ordinal);
            string[] parts = full.TrimStart('/').Split('/');
            for (int i = 0; i < parts.Length; i++)
            {
                bool drive = i == 0 && parts[i].Length == 2 && parts[i][1] == ':';
                if (!drive) parts[i] = Uri.EscapeDataString(parts[i]);
            }

            return (network ? "file://" : "file:///") + string.Join("/", parts);
        }

        // Copies the song to the temp cache under a plain name, original untouched
        private string MakeSafeCopy(Entry e)
        {
            try
            {
                string dir = Path.Combine(Application.temporaryCachePath, "BMA_SafeCopies");
                Directory.CreateDirectory(dir);
                string name = ((uint)e.Path.GetHashCode()).ToString("x8") + "_" + FileStamp(e.Path) + e.Ext;
                string copy = Path.Combine(dir, name);
                if (!File.Exists(copy) || new FileInfo(copy).Length != new FileInfo(e.Path).Length)
                    File.Copy(e.Path, copy, true);
                return copy;
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Could not make a safe copy of '{e.Path}': {ex.Message}");
                return null;
            }
        }

        private static AudioType GetAudioType(string ext)
        {
            switch (ext)
            {
                case ".ogg": return AudioType.OGGVORBIS;
                case ".wav": return AudioType.WAV;
                case ".aif":
                case ".aiff": return AudioType.AIFF;
                case ".mod": return AudioType.MOD;
                case ".s3m": return AudioType.S3M;
                case ".it": return AudioType.IT;
                case ".xm": return AudioType.XM;
                default: return AudioType.MPEG; // mp2, mp3, flac
            }
        }

        private void PrefetchNeighbour()
        {
            if (!_cfgPrefetch.Value) return;
            var list = GetTrackList(out MusicTrackQueue q);
            if (list == null || q == null) return;
            try
            {
                int next = Traverse.Create(q).Field("nextTrackIndex").GetValue<int>();
                if (next >= 0 && next < list.Count && _byTrack.TryGetValue(list[next], out Entry e))
                    StartCoroutine(PrefetchRoutine(e));
            }
            catch { }
        }

        // Current track lookup
        private bool TryReadCurrentIndex(MusicTrackQueue q, out int idx)
        {
            idx = -1;
            try
            {
                if (!_curIdxSearched)
                {
                    _curIdxSearched = true;
                    var fields = q.GetType().GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic);
                    _curIdxField = fields.FirstOrDefault(f => f.FieldType == typeof(int) && f.Name == "currentTrackIndex")
                                   ?? fields.FirstOrDefault(f => f.FieldType == typeof(int)
                                        && f.Name.IndexOf("current", StringComparison.OrdinalIgnoreCase) >= 0
                                        && f.Name.IndexOf("index", StringComparison.OrdinalIgnoreCase) >= 0);
                    Logger.LogInfo(_curIdxField != null
                        ? $"[BMA+] Current track index field: {_curIdxField.Name}"
                        : "[BMA+] No current track index field found on the queue, using last requested track.");
                }
                if (_curIdxField == null) return false;
                idx = (int)_curIdxField.GetValue(q);
                return true;
            }
            catch { return false; }
        }

        internal MusicTrack GetCurrentTrack()
        {
            try
            {
                var list = GetTrackList(out MusicTrackQueue q);
                if (list != null && q != null && TryReadCurrentIndex(q, out int idx) && idx >= 0 && idx < list.Count)
                    return list[idx];
            }
            catch { }
            return _lastRequested != null ? _lastRequested : null;
        }

        private MusicTrack ResolveTrackFromArgs(object[] args)
        {
            if (args == null) return null;
            var list = GetTrackList(out _);
            foreach (object a in args)
            {
                if (a is MusicTrack t) return t;
                if (a is int i && list != null && i >= 0 && i < list.Count) return list[i];
            }
            return null;
        }

        private bool IsMusicApp(object o)
        {
            return o != null && _musicAppType != null && _musicAppType.IsInstanceOfType(o);
        }

        // Reselect playback position
        private void CaptureResume(MusicTrack track)
        {
            _resumeTime = -1f;
            _resumeClipName = null;
            if (track == null) return;
            try
            {
                AudioClip clip = track.AudioClip;
                if (clip == null || clip == _placeholder) return;
                foreach (var s in FindObjectsOfType<AudioSource>())
                {
                    if (s == null || !s.isPlaying || s.clip == null || IsDeckBSource(s)) continue;
                    if (s.clip == clip || s.clip.name == clip.name)
                    {
                        _resumeTime = s.time;
                        _resumeSamples = s.timeSamples;
                        _resumeClipName = s.clip.name;
                        return;
                    }
                }
            }
            catch { }
        }

        private void StartResumeWatch(MusicTrack track)
        {
            if (track == null || _resumeTime < 0.5f || string.IsNullOrEmpty(_resumeClipName)) return;
            if (_resumeRoutine != null) StopCoroutine(_resumeRoutine);
            _resumeRoutine = StartCoroutine(ResumeWatch(track, _resumeClipName, _resumeTime, _resumeSamples, Time.unscaledTime));
        }

        private bool AnyMusicMixerPlaying()
        {
            try
            {
                foreach (var s in FindObjectsOfType<AudioSource>())
                {
                    if (s == null || !s.isPlaying || s.clip == null || IsDeckBSource(s)) continue;
                    var g = s.outputAudioMixerGroup;
                    if (g != null && g.name.IndexOf("music", StringComparison.OrdinalIgnoreCase) >= 0) return true;
                }
            }
            catch { }
            return false;
        }

        // After a reselect: jump back if the game restarted the song,
        // or start it again via PlayFrom if the game stopped it (the phone treats reselect as a toggle)
        private IEnumerator ResumeWatch(MusicTrack track, string clipName, float startTime, int startSamples, float startedAt)
        {
            var wait = new WaitForSecondsRealtime(0.05f);
            int attempts = 0;
            float silentSince = -1f;
            while (Time.unscaledTime - startedAt < 3f)
            {
                yield return wait;
                if (track == null) break;
                float expected = startTime + (Time.unscaledTime - startedAt);
                bool playing = false;
                foreach (var s in FindObjectsOfType<AudioSource>())
                {
                    if (s == null || !s.isPlaying || s.clip == null || s.clip.name != clipName || IsDeckBSource(s)) continue;
                    playing = true;
                    if (s.time + 1f < expected && expected < s.clip.length - 0.5f)
                    {
                        s.time = expected;
                        Logger.LogInfo($"[BMA+] Song restarted by the game, resumed '{clipName}' at {expected:0.0}s.");
                    }
                }

                if (playing) { silentSince = -1f; continue; }
                if (attempts >= 3) continue;
                if (silentSince < 0f) silentSince = Time.unscaledTime;
                if (Time.unscaledTime - silentSince < 0.3f) continue;

                // Only bring it back if the user did not pick another track
                if (GetCurrentTrack() != track || AnyMusicMixerPlaying()) break;
                try
                {
                    _guardUntil = 0f;
                    var list = GetTrackList(out _);
                    int idx = list != null ? list.IndexOf(track) : -1;
                    object mp = Core.Instance?.audioManager?.musicPlayer;
                    MethodInfo play = mp != null ? AccessTools.Method(mp.GetType(), "PlayFrom", new[] { typeof(int), typeof(int) }) : null;
                    if (idx < 0 || play == null)
                    {
                        Logger.LogWarning("[BMA+] Could not restart the song (PlayFrom not found on the music player).");
                        break;
                    }

                    if (attempts == 0)
                    {
                        play.Invoke(mp, new object[] { idx, startSamples });
                        Logger.LogInfo($"[BMA+] Reselect stopped '{clipName}', started it again at {startTime:0.0}s.");
                    }
                    else if (attempts == 1)
                    {
                        // Still silent: the player may be left paused
                        foreach (string name in new[] { "Play", "Resume", "UnPause", "Unpause" })
                        {
                            MethodInfo resume = AccessTools.Method(mp.GetType(), name, Type.EmptyTypes);
                            if (resume == null) continue;
                            resume.Invoke(mp, null);
                            Logger.LogInfo($"[BMA+] '{clipName}' still silent, called {name}().");
                            break;
                        }
                        foreach (var s in FindObjectsOfType<AudioSource>())
                            if (s != null && !s.isPlaying && s.clip != null && s.clip.name == clipName && !IsDeckBSource(s)) s.UnPause();
                    }
                    else
                    {
                        play.Invoke(mp, new object[] { idx, startSamples });
                        Logger.LogInfo($"[BMA+] '{clipName}' still silent, called PlayFrom once more.");
                    }
                    attempts++;
                    silentSince = -1f;
                }
                catch (Exception ex)
                {
                    Logger.LogWarning($"[BMA+] Could not restart the song: {ex.Message}");
                    break;
                }
            }

            _resumeRoutine = null;
        }

        // Pause / resume / rewind
        private void HandleNowPlayingRight()
        {
            float now = Time.unscaledTime;
            bool doublePress = now - _lastRightPressAt <= DoublePressSeconds;
            _lastRightPressAt = doublePress ? -10f : now; // third press starts over
            _guardUntil = 0f;
            if (doublePress) RewindSong();
            else if (_userPaused != null) ResumeUserPause();
            else PauseSong();
            RefreshNowPlaying(true);
        }

        private List<AudioSource> FindSongSources(MusicTrack track, bool playingOnly)
        {
            var result = new List<AudioSource>();
            AudioClip clip = track != null ? track.AudioClip : null;
            if (clip == null || clip == _placeholder) return result;
            foreach (var s in FindObjectsOfType<AudioSource>())
            {
                if (s == null || s.clip == null || (playingOnly && !s.isPlaying) || IsDeckBSource(s)) continue;
                if (s.clip == clip || s.clip.name == clip.name) result.Add(s);
            }
            return result;
        }

        // Calls the first parameterless method the music player has
        private bool CallMusicPlayer(params string[] names)
        {
            try
            {
                object mp = Core.Instance?.audioManager?.musicPlayer;
                if (mp == null) return false;
                foreach (string name in names)
                {
                    MethodInfo method = AccessTools.Method(mp.GetType(), name, Type.EmptyTypes);
                    if (method == null) continue;
                    method.Invoke(mp, null);
                    Logger.LogInfo($"[BMA+] Called {name}() on the music player.");
                    return true;
                }
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Music player call failed: {(ex.InnerException ?? ex).Message}");
            }
            return false;
        }

        // After resume/rewind: the game's player must agree the song is playing,
        // otherwise CurrentTrackTime reads 0 and the track button keeps the "not playing" look
        private void SyncPlayerState(MusicTrack track)
        {
            try
            {
                if (track == null) return;
                object mp = Core.Instance?.audioManager?.musicPlayer;
                if (mp == null) return;
                if (FindSongSources(track, true).Count == 0) return;
                Type t = mp.GetType();
                FieldInfo playing = AccessTools.Field(t, "isPlaying");
                FieldInfo was = AccessTools.Field(t, "wasPlayingLastFrame");
                if (playing != null && playing.FieldType == typeof(bool) && !(bool)playing.GetValue(mp))
                {
                    playing.SetValue(mp, true);
                    Logger.LogInfo("[BMA+] Music player state re-synced (isPlaying).");
                }
                if (was != null && was.FieldType == typeof(bool) && !(bool)was.GetValue(mp))
                    was.SetValue(mp, true);
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Could not sync the music player state: {ex.Message}");
            }
        }

        // Resets the song list buttons so disc rotation and highlight are evaluated again
        private void RefreshTrackButtons()
        {
            try
            {
                if (_npApp == null) return;
                if (_trackButtonType == null) _trackButtonType = AccessTools.TypeByName("Reptile.Phone.MusicPlayerTrackButton");
                if (_trackButtonType == null) return;
                Component[] buttons = _npApp.GetComponentsInChildren(_trackButtonType, true);
                foreach (var b in buttons)
                {
                    if (b == null) continue;
                    FieldInfo playingFlag = AccessTools.Field(_trackButtonType, "m_TrackIsPlaying");
                    if (playingFlag != null && playingFlag.FieldType == typeof(bool))
                        playingFlag.SetValue(b, false); // ConstantUpdate turns it back on for the current track

                    object sel = GetMember(b, "IsSelected");
                    if (sel is bool isSelected && isSelected)
                    {
                        MethodInfo onSelect = _trackButtonType.GetMethods(
                                BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)
                            .FirstOrDefault(m => m.Name == "OnSelect" && m.GetParameters().Length == 1
                                                 && m.GetParameters()[0].ParameterType == typeof(bool));
                        if (onSelect != null) onSelect.Invoke(b, new object[] { true });
                    }
                }
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Could not refresh the track buttons: {(ex.InnerException ?? ex).Message}");
            }
        }

        private void PauseSong()
        {
            MusicTrack track = GetCurrentTrack();
            var sources = FindSongSources(track, true);
            if (sources.Count == 0) return;
            if (_unpauseRoutine != null) StopCoroutine(_unpauseRoutine);
            _unpauseRoutine = null;
            _pausedSources.Clear();
            foreach (var s in sources) _pausedSources.Add(new KeyValuePair<AudioSource, int>(s, s.timeSamples));
            _userPaused = track;
            _userPausedAt = Time.unscaledTime;
            _pausedByPlayer = CallMusicPlayer("Pause", "ForcePaused");

            foreach (var p in _pausedSources)
                if (p.Key != null && p.Key.isPlaying) p.Key.Pause();
            Logger.LogInfo($"[BMA+] Paused '{track.Title}'.");
        }

        private void ResumeUserPause()
        {
            MusicTrack track = _userPaused;
            if (track == null) return;
            var saved = new List<KeyValuePair<AudioSource, int>>(_pausedSources);
            int samples = saved.Count > 0 ? saved[0].Value : 0;
            if (_pausedByPlayer) CallMusicPlayer("Play", "Resume", "UnPause", "Unpause");
            foreach (var p in saved)
            {
                AudioSource s = p.Key;
                if (s == null || s.clip == null) continue;
                if (!s.isPlaying) s.UnPause();
                // Continue from the paused position even if the game restarted it
                if (s.isPlaying && p.Value < s.clip.samples && Math.Abs(s.timeSamples - p.Value) > s.clip.frequency / 2)
                    s.timeSamples = p.Value;
            }

            _userPaused = null;
            _pausedSources.Clear();
            if (_unpauseRoutine != null) StopCoroutine(_unpauseRoutine);
            _unpauseRoutine = StartCoroutine(VerifyResume(track, samples));

            SyncPlayerState(track);
            RefreshTrackButtons();
            Logger.LogInfo($"[BMA+] Resumed '{track.Title}'.");
        }

        // Restarts at the paused position if the song is still silent after resuming
        private IEnumerator VerifyResume(MusicTrack track, int samples)
        {
            yield return new WaitForSecondsRealtime(0.2f);
            _unpauseRoutine = null;

            // Second sync after the game had a few frames to react
            if (track != null && GetCurrentTrack() == track)
            {
                SyncPlayerState(track);
                RefreshTrackButtons();
            }

            if (track == null || GetCurrentTrack() != track || FindSongSources(track, true).Count > 0) yield break;
            try
            {
                var list = GetTrackList(out _);
                int idx = list != null ? list.IndexOf(track) : -1;
                object mp = Core.Instance?.audioManager?.musicPlayer;
                MethodInfo play = mp != null ? AccessTools.Method(mp.GetType(), "PlayFrom", new[] { typeof(int), typeof(int) }) : null;
                if (idx >= 0 && play != null)
                {
                    _guardUntil = 0f;
                    play.Invoke(mp, new object[] { idx, samples });
                    Logger.LogInfo($"[BMA+] '{track.Title}' was still silent, started it again from the paused position.");
                }
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Could not resume the song: {ex.Message}");
            }
        }

        private void RewindSong()
        {
            MusicTrack track = GetCurrentTrack();
            if (track == null) return;

            // First press of the double press toggled pause: play again from sample 0
            if (_userPaused == track)
            {
                for (int i = 0; i < _pausedSources.Count; i++)
                    _pausedSources[i] = new KeyValuePair<AudioSource, int>(_pausedSources[i].Key, 0);
                foreach (var p in _pausedSources)
                    if (p.Key != null) p.Key.timeSamples = 0;
                ResumeUserPause();
            }
            else
            {
                if (_unpauseRoutine != null) StopCoroutine(_unpauseRoutine);
                foreach (var s in FindSongSources(track, false))
                {
                    s.timeSamples = 0;
                    if (!s.isPlaying) s.UnPause();
                }
                _unpauseRoutine = StartCoroutine(VerifyResume(track, 0));
                SyncPlayerState(track);
                RefreshTrackButtons();
            }
            Logger.LogInfo($"[BMA+] Rewound '{track.Title}' to the start.");
        }

        // Forget the pause when another song was picked or this one started again
        private void UpdateUserPause()
        {
            if (_userPaused == null) return;
            bool changed = GetCurrentTrack() != _userPaused;
            bool playingAgain = Time.unscaledTime - _userPausedAt > 0.5f
                && _pausedSources.Any(p => p.Key != null && p.Key.isPlaying);
            if (!changed && !playingAgain) return;
            _userPaused = null;
            _pausedSources.Clear();
            RefreshNowPlaying(true);
        }

        // Music volume
        private void HandleVolumeKey(string methodName)
        {
            bool up = methodName.EndsWith("Up", StringComparison.Ordinal);
            bool press = methodName.StartsWith("OnPress", StringComparison.Ordinal);
            float now = Time.unscaledTime;
            if (press)
            {
                _volPressAt = now;
                _volRepeatAt = now + 0.35f;
                ChangeVolume(up ? 1 : -1);
            }
            else if (now >= _volRepeatAt)
            {
                _volRepeatAt = now + 0.06f;
                ChangeVolume(up ? 1 : -1);
            }
        }

        private void ChangeVolume(int dir)
        {
            int v = Mathf.Clamp(_volume + dir * _cfgVolumeStep.Value, 0, 100);
            _npVolUntil = Time.unscaledTime + 1.5f;
            if (v == _volume)
            {
                UpdateVolumeText();
                return;
            }

            _volume = v;
            _volScanAt = 0f;
            UpdateVolumeText();
            RefreshNowPlaying(true);
        }

        private void UpdateVolumeText()
        {
            if (_npVol != null) _npVol.text = "Volume " + _volume + "%";
        }

        private void SaveVolume()
        {
            try
            {
                if (_cfgVolume != null && _cfgVolume.Value != _volume) _cfgVolume.Value = _volume;
            }
            catch { }
            try
            {
                if (_cfgVolumeB != null && _cfgVolumeB.Value != _bVolumeValue) _cfgVolumeB.Value = _bVolumeValue;
            }
            catch { }
        }

        private void ScanMusicSources()
        {
            _musicSources.Clear();
            AudioClip cur = null;
            MusicTrack t = GetCurrentTrack();
            if (t != null) cur = t.AudioClip;
            foreach (var s in FindObjectsOfType<AudioSource>())
            {
                if (s == null || !s.isPlaying || s.clip == null || IsDeckBSource(s)) continue;
                bool music = cur != null && cur != _placeholder && s.clip == cur;
                if (!music)
                {
                    var g = s.outputAudioMixerGroup;
                    music = g != null && g.name.IndexOf("music", StringComparison.OrdinalIgnoreCase) >= 0;
                }
                if (music) _musicSources.Add(s);
            }

            // Hand back sources that are no longer music
            var stale = _volInfo.Keys.Where(k => k == null || !_musicSources.Contains(k)).ToList();
            foreach (var k in stale)
            {
                if (k != null && Mathf.Approximately(k.volume, _volInfo[k].Last)) k.volume = _volInfo[k].Base;
                _volInfo.Remove(k);
            }
        }

        private void ApplyVolume()
        {
            if (_volume >= 100 && _volInfo.Count == 0) return;
            if (Time.unscaledTime >= _volScanAt)
            {
                _volScanAt = Time.unscaledTime + 0.5f;
                ScanMusicSources();
            }

            float f = _volume / 100f;
            for (int i = 0; i < _musicSources.Count; i++)
            {
                AudioSource s = _musicSources[i];
                if (s == null) continue;
                VolInfo info;
                if (!_volInfo.TryGetValue(s, out info))
                {
                    info = new VolInfo { Base = s.volume, Last = s.volume };
                    _volInfo[s] = info;
                }
                else if (!Mathf.Approximately(s.volume, info.Last))
                {
                    info.Base = s.volume; // game changed it (fade etc.)
                }

                s.volume = Mathf.Clamp01(info.Base * f);
                info.Last = s.volume;
            }
        }

        private void RestoreVolumes()
        {
            foreach (var kv in _volInfo)
            {
                if (kv.Key != null && Mathf.Approximately(kv.Key.volume, kv.Value.Last))
                    kv.Key.volume = kv.Value.Base;
            }
            _volInfo.Clear();
            _musicSources.Clear();
        }

        // Song list artwork
        private void ResolveButtonFields()
        {
            if (_btnResolved) return;
            _btnResolved = true;
            if (_trackButtonType == null) _trackButtonType = AccessTools.TypeByName("Reptile.Phone.MusicPlayerTrackButton");
            if (_trackButtonType == null) return;
            _btnDiscField = AccessTools.Field(_trackButtonType, "m_Disc");
            _btnSpeedField = AccessTools.Field(_trackButtonType, "m_DiscSpeed");
            _btnDefField = AccessTools.Field(_trackButtonType, "m_DiscSpritesDefault");
            _btnBlurField = AccessTools.Field(_trackButtonType, "m_DiscSpritesBlurred");
            _btnContentProp = AccessTools.Property(_trackButtonType, "AssignedContent");
            if (_btnDiscField == null || _btnContentProp == null)
                Logger.LogWarning("[BMA+] Track button fields (m_Disc / AssignedContent) not found, song list artwork disabled.");
        }

        // Audible right now (not paused, not stopped), evaluated once per frame
        private bool IsTrackSpinning(MusicTrack t)
        {
            if (_spinFrame != Time.frameCount)
            {
                _spinFrame = Time.frameCount;
                _spinTrack = null;
                MusicPlayer mp = GetMusicPlayer();
                if (mp != null && mp.IsPlaying)
                {
                    MusicTrack cur = GetCurrentTrack();
                    if (cur != null && cur != _userPaused) _spinTrack = cur;
                }
            }
            return t != null && t == _spinTrack;
        }

        private void HideButtonArt(ButtonArt st)
        {
            if (st == null) return;
            if (st.Root != null) st.Root.SetActive(false);
            if (st.Disc != null) st.Disc.enabled = true;
            st.HasArt = false;
        }

        private void SetupButtonArt(ButtonArt st, Image disc, MusicTrack track)
        {
            st.Disc = disc;
            st.DiscRt = disc.rectTransform;
            st.Track = track;
            st.Angle = 0f;
            st.Vel = 0f;
            st.Hold = false;
            Texture2D tex = null;
            if (track != null && _byTrack.TryGetValue(track, out Entry entry)) tex = LoadCover(entry);

            // No artwork or a game track: keep the game's disc
            if (tex == null)
            {
                HideButtonArt(st);
                return;
            }

            Transform parent = disc.transform.parent;
            if (parent == null) return;
            if (st.Root == null)
            {
                st.Root = NewUi("BMA_DiscArt", parent, typeof(CanvasRenderer), typeof(RawImage), typeof(LayoutElement));
                st.Root.GetComponent<LayoutElement>().ignoreLayout = true;
                st.Rt = st.Root.GetComponent<RectTransform>();
                st.Img = st.Root.GetComponent<RawImage>();
                st.Img.color = Color.white;
                st.Img.raycastTarget = false;
            }
            else if (st.Root.transform.parent != parent)
            {
                st.Root.transform.SetParent(parent, false);
            }

            // Centre-cropped square
            float ar = tex.height > 0 ? (float)tex.width / tex.height : 1f;
            Rect uv = new Rect(0f, 0f, 1f, 1f);
            if (ar > 1f) { uv.width = 1f / ar; uv.x = (1f - uv.width) * 0.5f; }
            else if (ar < 1f) { uv.height = ar; uv.y = (1f - uv.height) * 0.5f; }
            st.Img.uvRect = uv;
            st.Img.texture = tex;
            if (_btnSpeedField != null)
            {
                try
                {
                    object v = _btnSpeedField.GetValue(null == _openApp ? null : null);
                }
                catch { }
            }

            st.Root.SetActive(true);
            st.Root.transform.SetSiblingIndex(disc.transform.GetSiblingIndex() + 1);
            disc.enabled = false; // still updated by the game, just not drawn
            st.HasArt = true;
        }

        // Songs without artwork keep the game's disc picture but use the artwork's spin:
        // eases up to speed, slows softly, and stays at the stopped angle instead of snapping to 0
        private void SmoothVanillaDisc(ButtonArt st)
        {
            if (st == null || st.Disc == null || st.DiscRt == null || !st.Disc.enabled) return;
            float dt = Mathf.Min(Time.unscaledDeltaTime, 0.1f);
            bool spinning = IsTrackSpinning(st.Track);
            bool current = st.Track != null && st.Track == GetCurrentTrack();
            float discSpeed = Mathf.Max(1890f, Mathf.Abs(st.Speed));
            float target = spinning ? -discSpeed : 0f;
            float k = spinning ? 8f : 6f;
            st.Vel = Mathf.Lerp(st.Vel, target, 1f - Mathf.Exp(-k * dt));
            if (!spinning && Mathf.Abs(st.Vel) < 1f) st.Vel = 0f;
            if (spinning) st.Hold = true;

            // Another song is current and the disc is at rest: hand it back to the game
            if (!current && !spinning && st.Vel == 0f)
            {
                st.Hold = false;
                st.Angle = 0f;
                return;
            }

            // Never spun: leave it to the game
            if (!st.Hold)
            {
                st.Angle = 0f;
                return;
            }

            st.Angle = Mathf.Repeat(st.Angle + st.Vel * dt, 360f);
            st.DiscRt.localEulerAngles = new Vector3(0f, 0f, st.Angle);
        }

        // Re-applies the held angle after the game's own updates
        private void ApplyVanillaDiscHold()
        {
            if (_buttonArt.Count == 0) return;
            foreach (var pair in _buttonArt)
            {
                ButtonArt st = pair.Value;
                if (st == null || pair.Key == null || st.HasArt || !st.Hold) continue;
                if (st.Disc == null || st.DiscRt == null || !st.Disc.enabled) continue;
                st.DiscRt.localEulerAngles = new Vector3(0f, 0f, st.Angle);
            }
        }

        // Hook target after MusicPlayerTrackButton.SetContent / ConstantUpdate
        internal void UpdateButtonArt(Component b)
        {
            if (b == null) return;
            ButtonArt st;

            // Capture the game's disc pictures for deck B
            try
            {
                ResolveButtonFields();
                if (_discDefault == null && _btnDefField != null) _discDefault = _btnDefField.GetValue(b) as Sprite[];
                if (_discBlurred == null && _btnBlurField != null) _discBlurred = _btnBlurField.GetValue(b) as Sprite[];
                if (_vanillaDiscSprite == null && _discDefault != null && _discDefault.Length > 0 && _discDefault[0] != null)
                    _vanillaDiscSprite = _discDefault[0];
                if (_btnDiscField != null)
                {
                    Image d0 = _btnDiscField.GetValue(b) as Image;
                    if (d0 != null && d0.sprite != null && _vanillaDiscSprite == null)
                        _vanillaDiscSprite = d0.sprite;
                    if (d0 != null && _vanillaDiscSprite != null)
                    {
                        Color c0 = d0.color;
                        if (c0.a < 0.1f) c0 = Color.white;
                        _vanillaDiscColor = c0;
                    }
                }
            }
            catch { }

            if (!_cfgListArt.Value)
            {
                if (_buttonArt.TryGetValue(b, out st) && (st.HasArt || st.Track != null))
                {
                    HideButtonArt(st);
                    st.Track = null;
                    st.Hold = false;
                }
                return;
            }

            ResolveButtonFields();
            if (_btnDiscField == null || _btnContentProp == null) return;
            Image disc = _btnDiscField.GetValue(b) as Image;
            if (disc == null) return;
            MusicTrack track = _btnContentProp.GetValue(b, null) as MusicTrack;
            if (!_buttonArt.TryGetValue(b, out st))
            {
                st = new ButtonArt();
                _buttonArt[b] = st;
            }

            if (st.Track != track || st.Disc != disc || (st.HasArt && st.Root == null))
            {
                SetupButtonArt(st, disc, track);
                try
                {
                    // Disc speed the game uses (degrees per second)
                    object speed = _btnSpeedField != null ? _btnSpeedField.GetValue(b) : null;
                    if (speed is float f && f > 1f) { st.Speed = f; _lastDiscSpeed = f; }
                }
                catch { }
            }

            if (!st.HasArt || st.Root == null)
            {
                SmoothVanillaDisc(st);
                return;
            }

            // Cover cache entries can be evicted
            if (st.Img.texture == null)
            {
                Texture2D tex = null;
                if (st.Track != null && _byTrack.TryGetValue(st.Track, out Entry entry)) tex = LoadCover(entry);
                if (tex == null)
                {
                    HideButtonArt(st);
                    return;
                }
                st.Img.texture = tex;
            }

            // Same place and size as the disc, slightly smaller so corners fit while spinning
            RectTransform d = st.DiscRt;
            RectTransform r = st.Rt;
            r.anchorMin = d.anchorMin;
            r.anchorMax = d.anchorMax;
            r.pivot = d.pivot;
            r.anchoredPosition = d.anchoredPosition;
            r.sizeDelta = d.sizeDelta;
            float s = _cfgListArtScale.Value;
            r.localScale = new Vector3(s, s, 1f);

            // Smooth spin up and slow down
            float dt = Mathf.Min(Time.unscaledDeltaTime, 0.1f);
            bool spinning = IsTrackSpinning(st.Track);
            float minSpeed = 1890f;
            float discSpeed = Mathf.Max(minSpeed, Mathf.Abs(st.Speed));
            float target = spinning ? -discSpeed : 0f;
            float k = spinning ? 8f : 6f;
            st.Vel = Mathf.Lerp(st.Vel, target, 1f - Mathf.Exp(-k * dt));
            if (!spinning && Mathf.Abs(st.Vel) < 1f) st.Vel = 0f;
            st.Angle = Mathf.Repeat(st.Angle + st.Vel * dt, 360f);
            r.localEulerAngles = new Vector3(0f, 0f, st.Angle);
        }

        private void PruneButtonArt()
        {
            if (_buttonArt.Count == 0 || Time.unscaledTime < _btnPruneAt) return;
            _btnPruneAt = Time.unscaledTime + 2f;
            var dead = _buttonArt.Keys.Where(k => k == null).ToList();
            foreach (var k in dead) _buttonArt.Remove(k);
        }

        private void RestoreDiscs()
        {
            foreach (var pair in _buttonArt)
            {
                try
                {
                    ButtonArt st = pair.Value;
                    st.Hold = false;
                    if (st.Disc != null) st.Disc.enabled = true;
                    if (st.Root != null) Destroy(st.Root);
                }
                catch { }
            }
            _buttonArt.Clear();
        }

        // Elapsed / duration readout
        private AudioSource GetGameAudioSource()
        {
            try
            {
                MusicPlayer mp = GetMusicPlayer();
                if (mp == null) return null;
                if (_gameSrcField == null) _gameSrcField = AccessTools.Field(mp.GetType(), "audioSource");
                return _gameSrcField != null ? _gameSrcField.GetValue(mp) as AudioSource : null;
            }
            catch { return null; }
        }

        private static string FormatTime(int seconds)
        {
            if (seconds < 0) seconds = 0;
            int h = seconds / 3600;
            int m = (seconds % 3600) / 60;
            int s = seconds % 60;
            return h > 0 ? h + ":" + m.ToString("00") + ":" + s.ToString("00") : m + ":" + s.ToString("00");
        }

        // Text is only touched when the shown seconds change
        private static void SetTimeText(Text label, AudioSource src, ref long key)
        {
            if (label == null) return;
            int total = 0, elapsed = 0;
            if (src != null && src.clip != null)
            {
                total = Mathf.FloorToInt(src.clip.length);
                elapsed = Mathf.Clamp(Mathf.FloorToInt(src.time), 0, total);
            }

            long k = elapsed * 100000L + total;
            if (k == key) return;
            key = k;
            label.text = FormatTime(elapsed) + " / " + FormatTime(total);
        }

        private void UpdateNpTime()
        {
            if (_npTime == null) return;
            SetTimeText(_npTime, GetGameAudioSource(), ref _npTimeKey);
        }

        private void UpdateBTime()
        {
            if (_bTime == null) return;
            SetTimeText(_bTime, _bSource, ref _bTimeKey);
        }

        // Now Playing screen
        internal void OpenNowPlaying(Component app)
        {
            if (!_cfgNowPlaying.Value || app == null) return;
            if (_npVisible && _npApp == app)
            {
                RefreshNowPlaying(true);
                return;
            }

            if (_npVisible) CloseNowPlaying();
            try
            {
                if (_npRoot == null || _npApp != app) BuildNowPlaying(app);
                if (_npRoot == null) return;
                _npRoot.SetActive(true);
                _npRoot.transform.SetAsLastSibling();
                HideSiblings();
                _npVisible = true;
                _npVolUntil = 0f;
                if (_skinTexture == null) _skinLoadAttempted = false;
                _npLayoutKey = -1;
                ApplyNpLayout();
                UpdateNpBackdrop();
                RefreshNowPlaying(true);
                _npTimeKey = -1;
                UpdateNpTime();
            }
            catch (Exception ex)
            {
                Logger.LogError($"[BMA+] Could not open Now Playing: {ex}");
                CloseNowPlaying();
            }
        }

        internal void CloseNowPlaying()
        {
            SaveVolume();
            if (!_npVisible && _hidden.Count == 0) return;
            bool wasVisible = _npVisible;
            _npVisible = false;
            RestoreSiblings();
            if (_npRoot != null) _npRoot.SetActive(false);

            // Back on the list: buttons must show the real playing state
            if (wasVisible)
            {
                SyncPlayerState(GetCurrentTrack());
                RefreshTrackButtons();
            }
        }

        private void UpdateNowPlaying()
        {
            if (!_npVisible) return;
            if (_npRoot == null || _npApp == null || !_npApp.gameObject.activeInHierarchy || !_cfgNowPlaying.Value)
            {
                CloseNowPlaying();
                return;
            }

            ApplyNpLayout();
            UpdateNpBackdrop();
            RefreshNowPlaying(false);
            // Cache textures can be destroyed while inactive, reload when visible
            if (_npArt != null && _npArt.texture == null) RefreshNowPlaying(true);
            UpdateNpTime();
            if (_npVol != null)
            {
                bool show = Time.unscaledTime < _npVolUntil;
                if (_npVol.gameObject.activeSelf != show) _npVol.gameObject.SetActive(show);
            }
        }

        private void HideSiblings()
        {
            RestoreSiblings();
            if (_npParent == null || _npRoot == null) return;
            for (int i = 0; i < _npParent.childCount; i++)
            {
                Transform c = _npParent.GetChild(i);
                if (c == null || c == _npRoot.transform) continue;
                if (_bRoot != null && c == _bRoot.transform) continue; // deck B stays visible
                bool added = false;
                CanvasGroup g = c.GetComponent<CanvasGroup>();
                if (g == null)
                {
                    g = c.gameObject.AddComponent<CanvasGroup>();
                    added = true;
                }

                _hidden.Add(new HiddenInfo { Group = g, Alpha = g.alpha, Added = added });
                g.alpha = 0f;
            }
        }

        private void RestoreSiblings()
        {
            for (int i = 0; i < _hidden.Count; i++)
            {
                HiddenInfo h = _hidden[i];
                if (h.Group == null) continue;
                if (h.Added) Destroy(h.Group);
                else h.Group.alpha = h.Alpha;
            }
            _hidden.Clear();
        }

        private GameObject NewUi(string name, Transform parent, params Type[] extra)
        {
            var types = new Type[extra.Length + 1];
            types[0] = typeof(RectTransform);
            Array.Copy(extra, 0, types, 1, extra.Length);
            var go = new GameObject(name, types);
            go.layer = parent.gameObject.layer;
            go.transform.SetParent(parent, false);
            return go;
        }

        private static void Stretch(RectTransform r, float xMin, float yMin, float xMax, float yMax)
        {
            r.anchorMin = new Vector2(xMin, yMin);
            r.anchorMax = new Vector2(xMax, yMax);
            r.offsetMin = Vector2.zero;
            r.offsetMax = Vector2.zero;
        }

        private Text NewText(string name, Transform parent, FontStyle style, Color color,
                             float xMin, float yMin, float xMax, float yMax)
        {
            var go = NewUi(name, parent, typeof(CanvasRenderer), typeof(Text));
            Stretch(go.GetComponent<RectTransform>(), xMin, yMin, xMax, yMax);
            var t = go.GetComponent<Text>();
            t.font = GetFont();
            t.fontStyle = style;
            t.color = color;
            t.alignment = TextAnchor.MiddleCenter;
            t.horizontalOverflow = HorizontalWrapMode.Wrap;
            t.verticalOverflow = VerticalWrapMode.Truncate;
            t.resizeTextForBestFit = true;
            t.supportRichText = false;
            t.raycastTarget = false;
            return t;
        }

        private static void SetFit(Text t, int max, int min, float scale)
        {
            if (t == null) return;
            int maxSize = Mathf.Max(8, Mathf.RoundToInt(max * scale));
            int minSize = Mathf.Clamp(Mathf.RoundToInt(min * scale), 4, maxSize);
            t.resizeTextMaxSize = maxSize;
            t.resizeTextMinSize = minSize;
            t.fontSize = maxSize;
        }

        private Font GetFont()
        {
            if (_font != null) return _font;
            try
            {
                string[] names = (_cfgFontNames.Value ?? string.Empty)
                    .Split(new[] { ',' }, StringSplitOptions.RemoveEmptyEntries)
                    .Select(s => s.Trim())
                    .Where(s => s.Length > 0)
                    .ToArray();
                if (names.Length > 0)
                    _font = Font.CreateDynamicFontFromOSFont(names, 32);
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Could not create OS font: {ex.Message}");
                _font = null;
            }

            if (_font == null)
                _font = Resources.GetBuiltinResource<Font>("Arial.ttf");
            return _font;
        }

        private void BuildNowPlaying(Component app)
        {
            if (_npRoot != null) Destroy(_npRoot);
            _npRoot = null;
            Transform content = app.transform.Find("Content");
            Transform parent = content != null ? content : app.transform;
            _npParent = parent;
            _npApp = app;
            _npRoot = NewUi("BMA_NowPlaying", parent, typeof(LayoutElement));
            _npRoot.GetComponent<LayoutElement>().ignoreLayout = true;
            Stretch(_npRoot.GetComponent<RectTransform>(), 0f, 0f, 1f, 1f);

            // Solid backdrop (only without a PNG skin)
            var solid = NewUi("Background", _npRoot.transform, typeof(CanvasRenderer), typeof(Image));
            Stretch(solid.GetComponent<RectTransform>(), 0f, 0f, 1f, 1f);
            _npSolid = solid.GetComponent<Image>();
            _npSolid.color = new Color32(12, 15, 18, 255);
            _npSolid.raycastTarget = false;

            // Optional PNG skin
            var skin = NewUi("Backdrop_Skin", _npRoot.transform, typeof(CanvasRenderer), typeof(RawImage));
            Stretch(skin.GetComponent<RectTransform>(), 0f, 0f, 1f, 1f);
            _npSkin = skin.GetComponent<RawImage>();
            _npSkin.color = Color.white;
            _npSkin.raycastTarget = false;
            if (_skinTexture != null) _npSkin.texture = _skinTexture;
            skin.SetActive(false);

            // Artwork in its own frame to keep the cover's aspect ratio
            _npArtFrame = NewUi("ArtFrame", _npRoot.transform).GetComponent<RectTransform>();
            Stretch(_npArtFrame, 0.03f, 0.49f, 0.97f, 0.98f);
            var art = NewUi("Artwork", _npArtFrame, typeof(CanvasRenderer), typeof(RawImage), typeof(AspectRatioFitter));
            _npArt = art.GetComponent<RawImage>();
            _npArt.color = Color.white;
            _npArt.raycastTarget = false;
            _npFitter = art.GetComponent<AspectRatioFitter>();
            _npFitter.aspectMode = AspectRatioFitter.AspectMode.FitInParent;
            _npFitter.aspectRatio = 1f;

            // Text with relative anchors
            _npTitle = NewText("Title", _npRoot.transform, FontStyle.Bold, Color.white, 0.02f, 0.355f, 0.98f, 0.485f);
            _npArtist = NewText("Artist", _npRoot.transform, FontStyle.Normal, new Color32(200, 208, 216, 255), 0.02f, 0.27f, 0.98f, 0.355f);
            _npAlbum = NewText("Album", _npRoot.transform, FontStyle.Italic, new Color32(170, 180, 190, 255), 0.02f, 0.205f, 0.98f, 0.27f);
            _npTime = NewText("Time", _npRoot.transform, FontStyle.Bold, new Color32(200, 208, 216, 255), 0.02f, 0.14f, 0.98f, 0.205f);
            _npTime.text = "0:00 / 0:00";
            _npTimeKey = -1;
            _npInfo = NewText("Info", _npRoot.transform, FontStyle.Normal, new Color32(140, 150, 160, 255), 0.01f, 0.003f, 0.99f, 0.14f);
            _npInfo.lineSpacing = 0.9f;

            // Volume popup
            _npVol = NewText("Volume", _npRoot.transform, FontStyle.Bold, Color.white, 0.25f, 0.88f, 0.75f, 0.97f);
            var outline = _npVol.gameObject.AddComponent<Outline>();
            outline.effectColor = new Color(0f, 0f, 0f, 0.9f);
            outline.effectDistance = new Vector2(2f, -2f);
            _npVol.text = "Volume " + _volume + "%";
            _npVol.gameObject.SetActive(false);
            _npRoot.SetActive(false);
            _npLayoutKey = -1;
            _npScaleApplied = -1f;
            _npShown = null;
            var rect = _npRoot.GetComponent<RectTransform>().rect;
            Logger.LogInfo($"[BMA+] Now Playing screen built under '{GetPath(parent)}' ({rect.width:0}x{rect.height:0}).");
        }

        private static string GetPath(Transform t)
        {
            string p = t != null ? t.name : "?";
            int guard = 0;
            while (t != null && t.parent != null && guard++ < 6)
            {
                t = t.parent;
                p = t.name + "/" + p;
            }
            return p;
        }

        private void ApplyNpLayout()
        {
            if (_npRoot == null || _npArtFrame == null) return;
            bool zoomed = _cfgNpScreenSize.Value == AppScreenSizeMode.Zoomed;
            int key = zoomed ? 1 : 0;
            float width = _npRoot.GetComponent<RectTransform>().rect.width;
            if (width < 1f) width = NpReferenceWidth;
            float scale = Mathf.Clamp(width / NpReferenceWidth, 0.05f, 6f);
            if (key == _npLayoutKey && Mathf.Abs(scale - _npScaleApplied) < 0.01f) return;
            _npLayoutKey = key;
            _npScaleApplied = scale;
            if (zoomed) Stretch(_npArtFrame, 0.03f, 0.49f, 0.97f, 0.98f);
            else Stretch(_npArtFrame, 0.10f, 0.51f, 0.90f, 0.96f);
            SetFit(_npTitle, 160, 65, scale);
            SetFit(_npArtist, 115, 55, scale);
            SetFit(_npAlbum, 90, 45, scale);
            SetFit(_npTime, 85, 40, scale);
            SetFit(_npInfo, 75, 40, scale);
            SetFit(_npVol, 56, 24, scale);
        }

        private void UpdateNpBackdrop()
        {
            bool on = _cfgNpBackdrop.Value;
            if (on && _skinTexture == null && !_skinLoadAttempted)
                LoadSkinTexture();
            bool showSkin = on && _skinTexture != null;
            bool showSolid = on && !showSkin; // solid would show through the PNG's transparent pixels
            if (_npSolid != null && _npSolid.gameObject.activeSelf != showSolid)
                _npSolid.gameObject.SetActive(showSolid);
            if (_npSkin == null) return;
            if (_npSkin.gameObject.activeSelf != showSkin)
                _npSkin.gameObject.SetActive(showSkin);
        }

        private void LoadSkinTexture()
        {
            _skinLoadAttempted = true;
            try
            {
                string skinPath = SkinFilePath;
                if (!File.Exists(skinPath)) return;
                Texture2D texture = DecodeTexture(File.ReadAllBytes(skinPath), false);
                if (texture == null) return;
                texture.wrapMode = TextureWrapMode.Clamp;
                texture.filterMode = FilterMode.Bilinear;
                _skinTexture = texture;
                if (_npSkin != null) _npSkin.texture = _skinTexture;
                if (_bSkin != null) _bSkin.texture = _skinTexture;
                Logger.LogInfo("[BMA+] Loaded backdrop skin: " + skinPath);
            }
            catch (Exception ex)
            {
                Logger.LogWarning("[BMA+] Could not load the backdrop skin: " + ex.Message);
                _skinTexture = null;
            }
        }

        private void RefreshNowPlaying(bool force)
        {
            if (_npRoot == null) return;
            MusicTrack cur = GetCurrentTrack();
            if (!force && cur == _npShown) return;
            _npShown = cur;
            string title = cur != null ? cur.Title : string.Empty;
            string artist = cur != null ? cur.Artist : string.Empty;
            _npTitle.text = string.IsNullOrEmpty(title) ? "Nothing playing" : title;
            _npArtist.text = artist ?? string.Empty;
            _npAlbum.text = cur != null && _byTrack.TryGetValue(cur, out Entry shown) ? shown.Album : string.Empty;

            // First line shows which deck has the D-pad
            string deckTag = _cfgSecondDeck.Value ? "Deck A " + (DeckBActive ? "[off]" : "[ON]") + "  " : string.Empty;
            string info = deckTag + "Volume " + _volume + "%\nLeft: back  Right: " +
                          (_userPaused != null ? "play" : "pause");
            try
            {
                var list = GetTrackList(out _);
                int idx = list != null && cur != null ? list.IndexOf(cur) : -1;
                if (idx >= 0)
                    info = "Track " + (idx + 1) + " / " + list.Count + (_userPaused != null ? "  (Paused)" : "") + "\n" + info;
            }
            catch { }
            _npInfo.text = info;
            UpdateVolumeText();
            Texture tex = GetCoverFor(cur);
            _npArt.texture = tex;
            if (tex != null && tex.height > 0)
                _npFitter.aspectRatio = Mathf.Max(0.05f, (float)tex.width / tex.height);
        }

        // Second deck (Deck B)
        private List<MusicTrack> GetBList()
        {
            var list = GetTrackList(out _);
            if (list != null && list.Count > 0) return list;
            _bFallback.Clear();
            foreach (var e in _entries)
                if (e.Track != null) _bFallback.Add(e.Track);
            return _bFallback;
        }

        internal void OnMusicAppLifecycle(Component app, bool enable)
        {
            if (enable)
            {
                _openApp = app;
                _appOpen = true;
                _appInactiveFrames = 0;
                _deckBInput = false;   // always opens on deck A
                _bRepeatAt = 0f;
                _bLastRightAt = -10f;
                if (_cfgSecondDeck.Value && _cfgNowPlaying.Value)
                {
                    try
                    {
                        if (_bRoot == null || _bApp != app) BuildDeckB(app);
                    }
                    catch (Exception ex)
                    {
                        Logger.LogError($"[BMA+] Could not build deck B: {ex}");
                    }

                    if (_bRoot != null)
                    {
                        _bRoot.SetActive(true);
                        CloseDeckBNp();
                        var list = GetBList();
                        int i = list != null && _bTrack != null ? list.IndexOf(_bTrack) : -1;
                        if (i >= 0) _bSel = i;
                        _bRowsDirty = true;
                    }
                }
            }
            else
            {
                _appOpen = false;
                _deckBInput = false;
                if (_bRoot != null)
                {
                    CloseDeckBNp();
                    _bRoot.SetActive(false);
                }
                RestoreClipping();
            }
        }

        private void BuildDeckB(Component app)
        {
            DestroyDeckBUi();
            Transform content = app.transform.Find("Content");
            Transform parent = content != null ? content : app.transform;
            _bApp = app;
            _bRoot = NewUi("BMA_DeckB", parent, typeof(LayoutElement), typeof(CanvasGroup));
            _bRoot.GetComponent<LayoutElement>().ignoreLayout = true;
            _bGroup = _bRoot.GetComponent<CanvasGroup>();
            _bRootRect = _bRoot.GetComponent<RectTransform>();
            Stretch(_bRootRect, 0f, 0f, 1f, 1f);
            _bLastOffset = float.NaN;

            // Backdrops
            var solid = NewUi("Background", _bRoot.transform, typeof(CanvasRenderer), typeof(Image));
            Stretch(solid.GetComponent<RectTransform>(), 0f, 0f, 1f, 1f);
            _bSolid = solid.GetComponent<Image>();
            _bSolid.color = new Color32(12, 15, 18, 255);
            _bSolid.raycastTarget = false;
            solid.SetActive(false);
            var skin = NewUi("Backdrop_Skin", _bRoot.transform, typeof(CanvasRenderer), typeof(RawImage));
            Stretch(skin.GetComponent<RectTransform>(), 0f, 0f, 1f, 1f);
            _bSkin = skin.GetComponent<RawImage>();
            _bSkin.color = Color.white;
            _bSkin.raycastTarget = false;
            if (_skinTexture != null) _bSkin.texture = _skinTexture;
            skin.SetActive(false);

            // List view
            _bListRoot = NewUi("List", _bRoot.transform);
            Stretch(_bListRoot.GetComponent<RectTransform>(), 0f, 0f, 1f, 1f);
            _bHeader = NewText("Header", _bListRoot.transform, FontStyle.Bold, new Color32(200, 208, 216, 255),
                0.02f, 0.925f, 0.98f, 0.995f);
            _bRows = new BRow[BRowCount];
            for (int i = 0; i < BRowCount; i++)
            {
                float yMax = 0.915f - i * 0.182f;
                float yMin = yMax - 0.172f;
                var rowGo = NewUi("Row" + i, _bListRoot.transform, typeof(CanvasRenderer), typeof(Image));
                Stretch(rowGo.GetComponent<RectTransform>(), 0.015f, yMin, 0.985f, yMax);
                var bg = rowGo.GetComponent<Image>();
                bg.color = BRowNormal;
                bg.raycastTarget = false;
                var frame = NewUi("IconFrame", rowGo.transform);
                Stretch(frame.GetComponent<RectTransform>(), 0.01f, 0.06f, 0.27f, 0.94f);

                // Artwork, centre-cropped square
                var icon = NewUi("Icon", frame.transform, typeof(CanvasRenderer), typeof(RawImage), typeof(AspectRatioFitter));
                var iconImg = icon.GetComponent<RawImage>();
                iconImg.color = Color.white;
                iconImg.raycastTarget = false;
                var fit = icon.GetComponent<AspectRatioFitter>();
                fit.aspectMode = AspectRatioFitter.AspectMode.FitInParent;
                fit.aspectRatio = 1f;
                icon.SetActive(false);

                // Game disc copy for songs without artwork
                var discGo = NewUi("Disc", frame.transform, typeof(CanvasRenderer), typeof(Image), typeof(AspectRatioFitter));
                var discImg = discGo.GetComponent<Image>();
                discImg.color = Color.white;
                discImg.raycastTarget = false;
                discImg.preserveAspect = true;
                var discFit = discGo.GetComponent<AspectRatioFitter>();
                discFit.aspectMode = AspectRatioFitter.AspectMode.FitInParent;
                discFit.aspectRatio = 1f;
                discGo.SetActive(false);

                var title = NewText("Title", rowGo.transform, FontStyle.Bold, Color.white, 0.29f, 0.45f, 0.985f, 0.97f);
                title.alignment = TextAnchor.MiddleLeft;
                var artist = NewText("Artist", rowGo.transform, FontStyle.Normal, new Color32(200, 208, 216, 255), 0.29f, 0.03f, 0.985f, 0.47f);
                artist.alignment = TextAnchor.MiddleLeft;
                _bRows[i] = new BRow
                {
                    Root = rowGo,
                    Bg = bg,
                    Icon = iconImg,
                    IconRt = iconImg.rectTransform,
                    Fit = fit,
                    Disc = discImg,
                    DiscRt = discImg.rectTransform,
                    Title = title,
                    Artist = artist
                };
            }

            // Now Playing view
            _bNpRoot = NewUi("NowPlaying", _bRoot.transform);
            Stretch(_bNpRoot.GetComponent<RectTransform>(), 0f, 0f, 1f, 1f);
            _bArtFrame = NewUi("ArtFrame", _bNpRoot.transform).GetComponent<RectTransform>();
            Stretch(_bArtFrame, 0.03f, 0.49f, 0.97f, 0.98f);
            var art = NewUi("Artwork", _bArtFrame, typeof(CanvasRenderer), typeof(RawImage), typeof(AspectRatioFitter));
            _bArt = art.GetComponent<RawImage>();
            _bArt.color = Color.white;
            _bArt.raycastTarget = false;
            _bFitter = art.GetComponent<AspectRatioFitter>();
            _bFitter.aspectMode = AspectRatioFitter.AspectMode.FitInParent;
            _bFitter.aspectRatio = 1f;
            _bTitle = NewText("Title", _bNpRoot.transform, FontStyle.Bold, Color.white, 0.02f, 0.355f, 0.98f, 0.485f);
            _bArtist = NewText("Artist", _bNpRoot.transform, FontStyle.Normal, new Color32(200, 208, 216, 255), 0.02f, 0.27f, 0.98f, 0.355f);
            _bAlbum = NewText("Album", _bNpRoot.transform, FontStyle.Italic, new Color32(170, 180, 190, 255), 0.02f, 0.205f, 0.98f, 0.27f);
            _bTime = NewText("Time", _bNpRoot.transform, FontStyle.Bold, new Color32(200, 208, 216, 255), 0.02f, 0.14f, 0.98f, 0.205f);
            _bTime.text = "0:00 / 0:00";
            _bTimeKey = -1;
            _bInfo = NewText("Info", _bNpRoot.transform, FontStyle.Normal, new Color32(140, 150, 160, 255), 0.01f, 0.003f, 0.99f, 0.14f);
            _bInfo.lineSpacing = 0.9f;
            _bVol = NewText("Volume", _bNpRoot.transform, FontStyle.Bold, Color.white, 0.25f, 0.88f, 0.75f, 0.97f);
            var outline = _bVol.gameObject.AddComponent<Outline>();
            outline.effectColor = new Color(0f, 0f, 0f, 0.9f);
            outline.effectDistance = new Vector2(2f, -2f);
            _bVol.text = "Volume " + _bVolumeValue + "%";
            _bVol.gameObject.SetActive(false);
            _bNpRoot.SetActive(false);
            _bNpVisible = false;
            _bShown = null;
            _bLayoutKey = -1;
            _bScaleApplied = -1f;
            _bListCountSeen = -1;
            _bRowsDirty = true;
            _bDiscSpriteUsed = null;
            _bRoot.SetActive(false);
            Logger.LogInfo($"[BMA+] Deck B built beside '{GetPath(parent)}'.");
        }

        private void DestroyDeckBUi()
        {
            if (_bRoot != null) Destroy(_bRoot);
            _bRoot = null;
            _bRootRect = null;
            _bGroup = null;
            _bSolid = null;
            _bSkin = null;
            _bListRoot = null;
            _bNpRoot = null;
            _bHeader = null;
            _bRows = null;
            _bArtFrame = null;
            _bArt = null;
            _bFitter = null;
            _bTitle = null;
            _bArtist = null;
            _bAlbum = null;
            _bTime = null;
            _bInfo = null;
            _bVol = null;
            _bNpVisible = false;
            _bApp = null;
        }

        private void DestroyDeckB()
        {
            StopDeckB();
            if (_bSource != null) Destroy(_bSource.gameObject);
            _bSource = null;
            DestroyDeckBUi();
        }

        // Per frame
        private void UpdateDeckB()
        {
            try { UpdateDeckBPlayback(); }
            catch (Exception ex) { Logger.LogError($"[BMA+] Deck B playback: {ex.Message}"); }
            if (_appOpen)
            {
                if (_openApp == null) { _appOpen = false; _deckBInput = false; }
                else if (!_openApp.gameObject.activeInHierarchy)
                {
                    if (++_appInactiveFrames > 10) { _appOpen = false; _deckBInput = false; }
                }
                else _appInactiveFrames = 0;
            }

            bool want = _appOpen && _cfgSecondDeck.Value && _cfgNowPlaying.Value;
            if (!want)
            {
                if (_deckBInput)
                {
                    _deckBInput = false;
                    RefreshNowPlaying(true);
                }
                if (_bRoot != null && _bRoot.activeSelf) _bRoot.SetActive(false);
                RefreshClipping();
                return;
            }

            if (_bRoot == null)
            {
                try { BuildDeckB(_openApp); }
                catch (Exception ex) { Logger.LogError($"[BMA+] Could not build deck B: {ex}"); }
            }
            if (_bRoot == null) return;
            if (!_bRoot.activeSelf)
            {
                _bRoot.SetActive(true);
                _bRowsDirty = true;
            }

            if (Input.GetKeyDown(_cfgDeckToggleKey.Value)) ToggleDeck();
            UpdateBPlacement();
            ApplyBLayout();
            UpdateBBackdrop();

            // Dim the deck without the D-pad
            float alpha = DeckBActive ? 1f : 0.6f;
            if (_bGroup != null && !Mathf.Approximately(_bGroup.alpha, alpha))
            {
                _bGroup.alpha = alpha;
                _bRowsDirty = true;
            }

            var list = GetBList();
            if (list != null && list.Count != _bListCountSeen) _bRowsDirty = true;

            // Destroyed textures are reloaded even if the selection did not change
            if (_bNpVisible)
            {
                if (_bArt != null && _bArt.texture == null) RefreshDeckBNp();
            }
            else if (_bRows != null)
            {
                // Game disc picture may only be known after the list was first drawn
                if (_vanillaDiscSprite != _bDiscSpriteUsed) _bRowsDirty = true;

                for (int i = 0; i < _bRows.Length; i++)
                {
                    BRow row = _bRows[i];
                    if (row != null && row.Root != null && row.Root.activeSelf
                        && row.HasArt && row.Icon != null && row.Icon.texture == null)
                    {
                        _bRowsDirty = true;
                        break;
                    }
                }
            }

            if (_bRowsDirty && !_bNpVisible) UpdateDeckBRows();
            else if (_bRowsDirty) _bRowsDirty = false;
            if (!_bNpVisible) UpdateBRowSpin();
            if (_bNpVisible)
            {
                if (_bShown != _bTrack) RefreshDeckBNp();
                UpdateBTime();
                if (_bVol != null)
                {
                    bool show = Time.unscaledTime < _bVolUntil;
                    if (_bVol.gameObject.activeSelf != show) _bVol.gameObject.SetActive(show);
                }
            }

            RefreshClipping();
        }

        private void ToggleDeck()
        {
            if (_bRoot == null) return;
            _deckBInput = !_deckBInput;
            _bRepeatAt = 0f;
            _bLastRightAt = -10f;
            _lastRightPressAt = -10f;
            _bRowsDirty = true;
            RefreshNowPlaying(true);
            RefreshDeckBNp();
            Logger.LogInfo($"[BMA+] D-pad control is now on deck {(_deckBInput ? "B" : "A")}.");
        }

        private void UpdateBPlacement()
        {
            if (_bRootRect == null) return;
            RectTransform parentRect = _bRootRect.parent as RectTransform;
            float width = parentRect != null ? parentRect.rect.width : 0f;
            if (width <= 0f) width = NpReferenceWidth;
            float offset = width + _cfgSecondDeckGap.Value;
            if (Mathf.Abs(offset - _bLastOffset) < 0.01f) return;
            _bRootRect.offsetMin = new Vector2(offset, 0f);
            _bRootRect.offsetMax = new Vector2(offset, 0f);
            _bLastOffset = offset;
        }

        private void ApplyBLayout()
        {
            if (_bRoot == null || _bArtFrame == null) return;
            bool zoomed = _cfgNpScreenSize.Value == AppScreenSizeMode.Zoomed;
            int key = zoomed ? 1 : 0;
            float width = _bRootRect.rect.width;
            if (width < 1f) width = NpReferenceWidth;
            float scale = Mathf.Clamp(width / NpReferenceWidth, 0.05f, 6f);
            if (key == _bLayoutKey && Mathf.Abs(scale - _bScaleApplied) < 0.01f) return;
            _bLayoutKey = key;
            _bScaleApplied = scale;
            if (zoomed) Stretch(_bArtFrame, 0.03f, 0.49f, 0.97f, 0.98f);
            else Stretch(_bArtFrame, 0.10f, 0.51f, 0.90f, 0.96f);
            SetFit(_bTitle, 160, 65, scale);
            SetFit(_bArtist, 115, 55, scale);
            SetFit(_bAlbum, 90, 45, scale);
            SetFit(_bTime, 85, 40, scale);
            SetFit(_bInfo, 75, 40, scale);
            SetFit(_bVol, 56, 24, scale);
            SetFit(_bHeader, 60, 26, scale);
            if (_bRows != null)
            {
                foreach (var row in _bRows)
                {
                    SetFit(row.Title, 95, 40, scale);
                    SetFit(row.Artist, 70, 32, scale);
                }
            }
        }

        private void UpdateBBackdrop()
        {
            bool on = _cfgNpBackdrop.Value;
            if (on && _skinTexture == null && !_skinLoadAttempted)
                LoadSkinTexture();
            bool showSkin = on && _skinTexture != null;
            bool showSolid = !showSkin && (on || _cfgSecondDeckSolid.Value);
            if (_bSolid != null && _bSolid.gameObject.activeSelf != showSolid)
                _bSolid.gameObject.SetActive(showSolid);
            if (_bSkin == null) return;
            if (showSkin && _bSkin.texture != _skinTexture) _bSkin.texture = _skinTexture;
            if (_bSkin.gameObject.activeSelf != showSkin)
                _bSkin.gameObject.SetActive(showSkin);
        }

        // Deck B list
        private void EnsureBVisible(int count)
        {
            if (count == 0)
            {
                _bSel = 0;
                _bScroll = 0;
                return;
            }

            _bSel = Mathf.Clamp(_bSel, 0, count - 1);
            if (_bSel < _bScroll) _bScroll = _bSel;
            else if (_bSel >= _bScroll + BRowCount) _bScroll = _bSel - BRowCount + 1;
            int maxScroll = Mathf.Max(0, count - BRowCount);
            _bScroll = Mathf.Clamp(_bScroll, 0, maxScroll);
        }

        private void MoveBSelection(int delta)
        {
            var list = GetBList();
            int count = list != null ? list.Count : 0;
            if (count == 0) return;
            _bSel = ((_bSel + delta) % count + count) % count;
            EnsureBVisible(count);
            _bRowsDirty = true;
        }

        // Real cover of a song, null when it has none
        private Texture2D GetRealCover(MusicTrack t)
        {
            if (t != null && _byTrack.TryGetValue(t, out Entry e)) return LoadCover(e);
            return null;
        }

        // Picks one of the game's disc sprites, falls back to the first captured
        private Sprite PickDiscSprite(bool selected, bool blurred)
        {
            Sprite[] arr = blurred ? _discBlurred : _discDefault;
            int i = selected ? 1 : 0;
            if (arr != null && arr.Length > 0)
            {
                if (i >= arr.Length) i = arr.Length - 1;
                if (arr[i] != null) return arr[i];
            }
            return _vanillaDiscSprite;
        }

        // Same look as deck A's list: centre-cropped cover, or a copy of the game's disc without one
        private void ApplyBRowDisc(BRow row, Texture2D tex)
        {
            if (tex != null)
            {
                float ar = tex.height > 0 ? (float)tex.width / tex.height : 1f;
                Rect uv = new Rect(0f, 0f, 1f, 1f);
                if (ar > 1f) { uv.width = 1f / ar; uv.x = (1f - uv.width) * 0.5f; }
                else if (ar < 1f) { uv.height = ar; uv.y = (1f - uv.height) * 0.5f; }
                row.Icon.uvRect = uv;
                row.Icon.texture = tex;
                row.Fit.aspectRatio = 1f;
                row.Icon.gameObject.SetActive(true);
                row.Disc.gameObject.SetActive(false);
                row.HasArt = true;
                row.ShowDisc = false;
            }
            else if (_vanillaDiscSprite != null)
            {
                row.Disc.sprite = PickDiscSprite(false, false);
                row.Disc.color = _vanillaDiscColor;
                row.Icon.texture = null;
                row.Icon.gameObject.SetActive(false);
                row.Disc.gameObject.SetActive(true);
                row.HasArt = false;
                row.ShowDisc = true;
            }
            else
            {
                // Game disc not known yet
                row.Icon.texture = null;
                row.Icon.gameObject.SetActive(false);
                row.Disc.gameObject.SetActive(false);
                row.HasArt = false;
                row.ShowDisc = false;
            }
        }

        // Spin up / slow down, same speed, direction and blend as deck A
        private void UpdateBRowSpin()
        {
            if (_bRows == null) return;
            float dt = Mathf.Min(Time.unscaledDeltaTime, 0.1f);
            bool deckPlaying = _bSource != null && _bTrack != null && _bSource.isPlaying && !_bPaused;
            float minSpeed = 1890f;
            float discSpeed = Mathf.Max(minSpeed, Mathf.Abs(_lastDiscSpeed));
            float artScale = _cfgListArtScale.Value;
            for (int i = 0; i < _bRows.Length; i++)
            {
                BRow row = _bRows[i];
                if (row == null || row.Root == null || !row.Root.activeSelf) continue;
                if (!row.HasArt && !row.ShowDisc) continue;

                bool isDeckTrack = row.Track != null && row.Track == _bTrack;
                bool spinning = deckPlaying && isDeckTrack;

                // Disc without artwork: deck song uses the selected sprite (blurred while playing)
                if (row.ShowDisc)
                {
                    Sprite wanted = isDeckTrack
                        ? PickDiscSprite(true, spinning)
                        : PickDiscSprite(false, false);
                    if (wanted != null && row.Disc.sprite != wanted) row.Disc.sprite = wanted;
                }

                float target = spinning ? -discSpeed : 0f;
                float k = spinning ? 8f : 6f;
                row.Vel = Mathf.Lerp(row.Vel, target, 1f - Mathf.Exp(-k * dt));
                if (!spinning && Mathf.Abs(row.Vel) < 1f) row.Vel = 0f;
                row.Angle = Mathf.Repeat(row.Angle + row.Vel * dt, 360f);

                RectTransform r = row.HasArt ? row.IconRt : row.DiscRt;
                float s = row.HasArt ? artScale : 1f;
                r.localScale = new Vector3(s, s, 1f);
                r.localEulerAngles = new Vector3(0f, 0f, row.Angle);
            }
        }

        private void UpdateDeckBRows()
        {
            _bRowsDirty = false;
            if (_bRows == null) return;
            var list = GetBList();
            int count = list != null ? list.Count : 0;
            _bListCountSeen = count;
            EnsureBVisible(count);
            _bDiscSpriteUsed = _vanillaDiscSprite;
            for (int i = 0; i < _bRows.Length; i++)
            {
                BRow row = _bRows[i];
                int idx = _bScroll + i;
                if (idx >= count)
                {
                    row.Root.SetActive(false);
                    row.Track = null;
                    row.HasArt = false;
                    row.ShowDisc = false;
                    continue;
                }

                MusicTrack t = list[idx];
                row.Root.SetActive(true);
                row.Title.text = t != null && !string.IsNullOrEmpty(t.Title) ? t.Title : "?";
                row.Artist.text = t != null && t.Artist != null ? t.Artist : string.Empty;

                // A row showing another song starts from a resting disc
                if (row.Track != t)
                {
                    row.Track = t;
                    row.Angle = 0f;
                    row.Vel = 0f;
                }
                ApplyBRowDisc(row, GetRealCover(t));

                bool playing = t != null && t == _bTrack;
                row.Bg.color = idx == _bSel ? BRowSelected : (playing ? BRowPlaying : BRowNormal);
            }

            UpdateBHeader();
        }

        private void UpdateBHeader()
        {
            if (_bHeader == null) return;
            _bHeader.text = "DECK B " + (DeckBActive ? "[ACTIVE]" : "[idle]") + "   " + _cfgDeckToggleKey.Value + ": switch deck";
        }

        // Deck B Now Playing
        private void OpenDeckBNp()
        {
            if (_bNpRoot == null || _bListRoot == null) return;
            _bNpVisible = true;
            _bListRoot.SetActive(false);
            _bNpRoot.SetActive(true);
            _bVolUntil = 0f;
            _bShown = null;
            RefreshDeckBNp();
            _bTimeKey = -1;
            UpdateBTime();
        }

        private void CloseDeckBNp()
        {
            SaveVolume();
            if (_bNpRoot == null || _bListRoot == null) { _bNpVisible = false; return; }
            _bNpVisible = false;
            _bNpRoot.SetActive(false);
            _bListRoot.SetActive(true);
            _bRowsDirty = true;
        }

        private void UpdateBVolText()
        {
            if (_bVol != null) _bVol.text = "Volume " + _bVolumeValue + "%";
        }

        private void RefreshDeckBNp()
        {
            if (_bNpRoot == null) return;
            MusicTrack cur = _bTrack;
            _bShown = cur;
            string title = cur != null ? cur.Title : string.Empty;
            string artist = cur != null ? cur.Artist : string.Empty;
            _bTitle.text = string.IsNullOrEmpty(title) ? "Nothing playing" : title;
            _bArtist.text = artist ?? string.Empty;
            _bAlbum.text = cur != null && _byTrack.TryGetValue(cur, out Entry shown) ? shown.Album : string.Empty;
            string info = "Deck B " + (DeckBActive ? "[ON]" : "[off]") + "  Volume " + _bVolumeValue + "%\nLeft: back  Right: " +
                          (_bPaused ? "play" : "pause");
            try
            {
                var list = GetBList();
                int idx = list != null && cur != null ? list.IndexOf(cur) : -1;
                if (idx >= 0)
                    info = "Track " + (idx + 1) + " / " + list.Count + (_bPaused ? "  (Paused)" : "") + "\n" + info;
            }
            catch { }
            _bInfo.text = info;
            UpdateBVolText();
            Texture tex = GetCoverFor(cur);
            _bArt.texture = tex;
            if (tex != null && tex.height > 0)
                _bFitter.aspectRatio = Mathf.Max(0.05f, (float)tex.width / tex.height);
        }

        // Deck B input (called from the phone hooks while deck B has the D-pad)
        internal void HandleDeckBRightPress()
        {
            if (_bNpVisible) HandleDeckBNowPlayingRight();
            else DeckBListRight();
        }

        private void DeckBListRight()
        {
            var list = GetBList();
            if (list == null || list.Count == 0) return;
            _bSel = Mathf.Clamp(_bSel, 0, list.Count - 1);
            MusicTrack t = list[_bSel];
            if (t == null) return;
            if (t == _bTrack && _bSource != null && _bSource.clip != null)
            {
                // Already playing here: only open the screen (a paused song resumes)
                if (_bPaused) ResumeDeckB();
            }
            else
            {
                PlayDeckB(t);
            }

            if (_bTrack != null) OpenDeckBNp();
        }

        private void HandleDeckBNowPlayingRight()
        {
            float now = Time.unscaledTime;
            bool doublePress = now - _bLastRightAt <= DoublePressSeconds;
            _bLastRightAt = doublePress ? -10f : now;
            if (doublePress) RewindDeckB();
            else if (_bPaused) ResumeDeckB();
            else PauseDeckB();
            RefreshDeckBNp();
        }

        internal void HandleDeckBVertical(string methodName)
        {
            bool up = methodName.EndsWith("Up", StringComparison.Ordinal);
            bool press = methodName.StartsWith("OnPress", StringComparison.Ordinal);
            float now = Time.unscaledTime;
            bool act;
            if (press)
            {
                _bRepeatAt = now + 0.35f;
                act = true;
            }
            else if (now >= _bRepeatAt)
            {
                _bRepeatAt = now + (_bNpVisible ? 0.06f : 0.08f);
                act = true;
            }
            else act = false;
            if (!act) return;
            if (_bNpVisible) ChangeVolumeB(up ? 1 : -1);
            else MoveBSelection(up ? -1 : 1);
        }

        private void ChangeVolumeB(int dir)
        {
            int v = Mathf.Clamp(_bVolumeValue + dir * _cfgVolumeStep.Value, 0, 100);
            _bVolUntil = Time.unscaledTime + 1.5f;
            if (v == _bVolumeValue)
            {
                UpdateBVolText();
                return;
            }

            _bVolumeValue = v;
            if (_bSource != null) _bSource.volume = v / 100f;
            UpdateBVolText();
            RefreshDeckBNp();
        }

        // Deck B audio
        private void EnsureBSource()
        {
            if (_bSource == null)
            {
                var go = new GameObject("BMA_DeckB_Audio");
                go.transform.SetParent(transform, false);
                _bSource = go.AddComponent<AudioSource>();
                _bSource.playOnAwake = false;
                _bSource.loop = false;
                _bSource.spatialBlend = 0f;
            }

            // Game's music mixer group, so the game's music volume applies to deck B
            if (_musicMixerGroup == null)
            {
                try
                {
                    foreach (var s in FindObjectsOfType<AudioSource>())
                    {
                        if (s == null || s == _bSource) continue;
                        var g = s.outputAudioMixerGroup;
                        if (g != null && g.name.IndexOf("music", StringComparison.OrdinalIgnoreCase) >= 0)
                        {
                            _musicMixerGroup = g;
                            break;
                        }
                    }
                }
                catch { }
            }

            if (_musicMixerGroup != null && _bSource.outputAudioMixerGroup != _musicMixerGroup)
                _bSource.outputAudioMixerGroup = _musicMixerGroup;
        }

        private bool PlayDeckB(MusicTrack track)
        {
            if (track == null) return false;
            AudioClip clip = null;
            bool owned = false;
            try
            {
                if (_byTrack.TryGetValue(track, out Entry entry))
                {
                    clip = LoadClipBlocking(entry); // deck B always uses its own clip
                    owned = clip != null;
                }
                else
                {
                    clip = track.AudioClip;         // game track
                }
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Deck B could not load '{track.Title}': {ex.Message}");
                clip = null;
            }

            if (clip == null || clip == _placeholder)
            {
                Logger.LogWarning($"[BMA+] Deck B could not play '{track.Title}'.");
                return false;
            }

            EnsureBSource();
            AudioClip oldClip = _bClip;
            bool oldOwned = _bClipOwned;
            _bSource.Stop();
            if (owned) clip.name = track.Title;
            _bSource.clip = clip;
            _bSource.volume = _bVolumeValue / 100f;
            _bSource.timeSamples = 0;
            _bSource.Play();
            _bClip = clip;
            _bClipOwned = owned;
            _bTrack = track;
            _bPaused = false;
            _bStartedAt = Time.unscaledTime;
            _bShown = null;
            _bRowsDirty = true;
            if (oldOwned && oldClip != null && oldClip != clip) Destroy(oldClip);
            Logger.LogInfo($"[BMA+] Deck B playing '{track.Title}'.");
            return true;
        }

        private void StopDeckB()
        {
            if (_bSource != null)
            {
                _bSource.Stop();
                _bSource.clip = null;
            }
            if (_bClipOwned && _bClip != null) Destroy(_bClip);
            _bClip = null;
            _bClipOwned = false;
            _bTrack = null;
            _bPaused = false;
            _bShown = null;
            _bRowsDirty = true;
        }

        private void PauseDeckB()
        {
            if (_bSource == null || _bTrack == null || !_bSource.isPlaying) return;
            _bSource.Pause();
            _bPaused = true;
            _bRowsDirty = true;
            Logger.LogInfo($"[BMA+] Deck B paused '{_bTrack.Title}'.");
        }

        private void ResumeDeckB()
        {
            if (_bSource == null || _bTrack == null)
            {
                _bPaused = false;
                return;
            }
            _bSource.UnPause();
            _bPaused = false;
            _bStartedAt = Time.unscaledTime;
            _bRowsDirty = true;
            Logger.LogInfo($"[BMA+] Deck B resumed '{_bTrack.Title}'.");
        }

        private void RewindDeckB()
        {
            if (_bSource == null || _bTrack == null || _bSource.clip == null) return;
            _bSource.timeSamples = 0;
            if (_bPaused)
            {
                _bSource.UnPause();
                _bPaused = false;
            }
            if (!_bSource.isPlaying) _bSource.Play();
            _bStartedAt = Time.unscaledTime;
            _bRowsDirty = true;
            Logger.LogInfo($"[BMA+] Deck B rewound '{_bTrack.Title}' to the start.");
        }

        // Moves on to the next song when the current one ends
        private void UpdateDeckBPlayback()
        {
            if (_bSource == null || _bTrack == null || _bPaused) return;
            if (_bSource.isPlaying) return;
            if (Time.unscaledTime - _bStartedAt < 2f) return;
            AdvanceDeckB();
        }

        private void AdvanceDeckB()
        {
            var list = GetBList();
            if (list == null || list.Count == 0)
            {
                StopDeckB();
                return;
            }

            int idx = list.IndexOf(_bTrack);
            int tries = Math.Min(3, list.Count);
            for (int i = 1; i <= tries; i++)
            {
                int n = ((idx < 0 ? -1 : idx) + i) % list.Count;
                if (PlayDeckB(list[n])) return;
            }

            StopDeckB();
        }

        // Widens the phone's clipping masks so deck B shows on the right
        private void RefreshClipping()
        {
            bool want = _appOpen && _cfgSecondDeck.Value && _cfgNowPlaying.Value && _bRoot != null
                        && _bRoot.activeSelf && _cfgSecondDeckUnclip.Value;
            if (!want)
            {
                if (_expandedClippers.Count > 0 || _clippersDiscovered)
                    RestoreClipping();
                return;
            }

            RectTransform deckRect = _bRootRect;
            if (deckRect == null) return;
            if (!_clippersDiscovered)
            {
                _clippersDiscovered = true;
                string chain = string.Empty;
                for (Transform t = _bRoot.transform.parent; t != null; t = t.parent)
                {
                    RectMask2D clipper = t.GetComponent<RectMask2D>();
                    bool stencil = t.GetComponent<Mask>() != null;
                    if (clipper != null)
                    {
                        ClipperState state = new ClipperState();
                        state.Mask = clipper;
                        state.OriginalPadding = clipper.padding;
                        _expandedClippers.Add(state);
                    }
                    if (clipper != null || stencil)
                        chain += (chain.Length > 0 ? ", " : string.Empty) + t.name + (clipper != null ? " [RectMask2D]" : " [Mask]");
                }

                Logger.LogInfo(_expandedClippers.Count > 0
                    ? "[BMA+] Deck B: widening " + _expandedClippers.Count + " phone clipper(s) to the right: " + chain
                    : "[BMA+] Deck B: no RectMask2D found above the app content" + (chain.Length > 0 ? " (other masks: " + chain + ")" : string.Empty) + ".");
            }

            deckRect.GetWorldCorners(_deckCorners);
            float deckRightWorld = Mathf.Max(_deckCorners[2].x, _deckCorners[3].x);
            for (int i = 0; i < _expandedClippers.Count; i++)
            {
                RectMask2D mask = _expandedClippers[i].Mask;
                if (mask == null) continue;
                RectTransform maskRect = mask.transform as RectTransform;
                if (maskRect == null) continue;
                float scale = Mathf.Abs(maskRect.lossyScale.x);
                if (scale < 0.000001f) continue;
                maskRect.GetWorldCorners(_maskCorners);
                float maskRightWorld = Mathf.Max(_maskCorners[2].x, _maskCorners[3].x);
                float extra = Mathf.Max(0f, (deckRightWorld - maskRightWorld) / scale);
                Vector4 padding = _expandedClippers[i].OriginalPadding;
                padding.z -= extra + 2f;
                if (mask.padding != padding)
                    mask.padding = padding;
            }
        }

        private void RestoreClipping()
        {
            for (int i = 0; i < _expandedClippers.Count; i++)
            {
                if (_expandedClippers[i].Mask != null)
                    _expandedClippers[i].Mask.padding = _expandedClippers[i].OriginalPadding;
            }
            _expandedClippers.Clear();
            _clippersDiscovered = false;
        }

        // Cover art
        private static readonly string[] ImageExts = { ".png", ".jpg", ".jpeg" };
        private static readonly string[] FolderCoverNames = { "cover", "folder", "front", "album", "artwork" };

        private Texture GetCoverFor(MusicTrack t)
        {
            if (t != null && _byTrack.TryGetValue(t, out Entry e))
            {
                Texture2D tex = LoadCover(e);
                if (tex != null) return tex;
            }
            return GetCoverPlaceholder();
        }

        private Texture2D LoadCover(Entry e)
        {
            if (_coverNone.Contains(e.Path)) return null;
            if (_coverCache.TryGetValue(e.Path, out Texture2D cached) && cached != null)
            {
                _coverOrder.Remove(e.Path);
                _coverOrder.AddLast(e.Path);
                return cached;
            }

            byte[] bytes = null;
            string side = FindSidecarImage(e.Path);
            if (_cfgPreferSidecar.Value && side != null) bytes = SafeReadAll(side);
            if (bytes == null) bytes = CoverArtReader.ReadEmbedded(e.Path);
            if (bytes == null && side != null) bytes = SafeReadAll(side);
            Texture2D tex = bytes != null ? DecodeTexture(bytes, true) : null;
            if (tex == null)
            {
                _coverNone.Add(e.Path);
                return null;
            }

            _coverCache[e.Path] = tex;
            _coverOrder.Remove(e.Path);
            _coverOrder.AddLast(e.Path);
            if (_coverOrder.Count > MaxCoverCache)
            {
                HashSet<string> pinned = BuildPinnedCovers();
                var node = _coverOrder.First;
                while (_coverOrder.Count > MaxCoverCache && node != null)
                {
                    var next = node.Next;
                    string oldest = node.Value;
                    if (!string.Equals(oldest, e.Path, StringComparison.OrdinalIgnoreCase)
                        && !pinned.Contains(oldest))
                    {
                        _coverOrder.Remove(node);
                        if (_coverCache.TryGetValue(oldest, out Texture2D old))
                        {
                            _coverCache.Remove(oldest);
                            if (old != null) Destroy(old);
                        }
                    }
                    node = next;
                }
            }

            return tex;
        }

        private void PinCover(HashSet<string> set, MusicTrack track)
        {
            if (track != null && _byTrack.TryGetValue(track, out Entry entry)
                && !string.IsNullOrEmpty(entry.Path))
                set.Add(entry.Path);
        }

        // Artwork visible on either deck is kept out of cache eviction
        private HashSet<string> BuildPinnedCovers()
        {
            var pinned = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
            try
            {
                PinCover(pinned, GetCurrentTrack());
                PinCover(pinned, _npShown);
                PinCover(pinned, _bTrack);
                PinCover(pinned, _bShown);

                // Deck A list artwork, ignored while Now Playing hides the list
                if (!_npVisible)
                {
                    foreach (var pair in _buttonArt)
                    {
                        ButtonArt art = pair.Value;
                        if (art != null && art.Root != null && art.Root.activeInHierarchy)
                            PinCover(pinned, art.Track);
                    }
                }

                // Deck B list artwork, only while its list is visible
                if (_bRoot != null && _bRoot.activeInHierarchy && !_bNpVisible && _bRows != null)
                {
                    var list = GetBList();
                    int count = list != null ? list.Count : 0;
                    for (int i = 0; i < _bRows.Length; i++)
                    {
                        BRow row = _bRows[i];
                        int index = _bScroll + i;
                        if (row != null && row.Root != null && row.Root.activeInHierarchy
                            && index >= 0 && index < count)
                            PinCover(pinned, list[index]);
                    }
                }
            }
            catch { }
            return pinned;
        }

        private void DropCover(string path)
        {
            _coverNone.Remove(path);
            _coverOrder.Remove(path);
            if (_coverCache.TryGetValue(path, out Texture2D tex))
            {
                _coverCache.Remove(path);
                if (tex != null) Destroy(tex);
            }
        }

        private void ClearCoverCache()
        {
            foreach (var pair in _coverCache)
                if (pair.Value != null) Destroy(pair.Value);
            _coverCache.Clear();
            _coverOrder.Clear();
            _coverNone.Clear();
        }

        private static byte[] SafeReadAll(string path)
        {
            try { return File.ReadAllBytes(path); }
            catch { return null; }
        }

        private static string FindSidecarImage(string songPath)
        {
            try
            {
                string dir = Path.GetDirectoryName(songPath);
                string baseName = Path.GetFileNameWithoutExtension(songPath);
                foreach (string ext in ImageExts)
                {
                    string c = Path.Combine(dir, baseName + ext);
                    if (File.Exists(c)) return c;
                }

                foreach (string n in FolderCoverNames)
                {
                    foreach (string ext in ImageExts)
                    {
                        string c = Path.Combine(dir, n + ext);
                        if (File.Exists(c)) return c;
                    }
                }
            }
            catch { }
            return null;
        }

        private static Texture2D DecodeTexture(byte[] bytes, bool markNonReadable)
        {
            if (bytes == null || bytes.Length < 8) return null;
            try
            {
                var tex = new Texture2D(2, 2, TextureFormat.RGBA32, false);
                if (!ImageConversion.LoadImage(tex, bytes, markNonReadable))
                {
                    UnityEngine.Object.Destroy(tex);
                    return null;
                }
                tex.wrapMode = TextureWrapMode.Clamp;
                tex.filterMode = FilterMode.Bilinear;
                return tex;
            }
            catch { return null; }
        }

        private Texture2D GetCoverPlaceholder()
        {
            if (_coverPlaceholder != null) return _coverPlaceholder;
            const int size = 256;
            var tex = new Texture2D(size, size, TextureFormat.RGBA32, false);
            tex.filterMode = FilterMode.Bilinear;
            Color32 bg = new Color32(30, 36, 44, 0);   // transparent corners
            Color32 disc = new Color32(12, 14, 18, 255);
            Color32 groove = new Color32(28, 32, 38, 255);
            Color32 label = new Color32(46, 96, 160, 255);
            var px = new Color32[size * size];
            float c = (size - 1) * 0.5f;
            for (int y = 0; y < size; y++)
            {
                for (int x = 0; x < size; x++)
                {
                    float dx = x - c, dy = y - c;
                    float d = Mathf.Sqrt(dx * dx + dy * dy);
                    Color32 col = bg;
                    if (d <= 112f)
                    {
                        col = disc;
                        if (d > 44f && ((int)d % 7) == 0) col = groove;
                    }
                    if (d <= 38f) col = label;
                    if (d <= 6f) col = bg;
                    px[y * size + x] = col;
                }
            }

            tex.SetPixels32(px);
            tex.Apply(false, false);
            _coverPlaceholder = tex;
            return tex;
        }

        // Phone font fallback (TextMeshPro through reflection)

        // Adds OS fonts to the fallback list of the music app fonts and the phone's POLYESTER font
        private void ApplyPhoneFontFallback(Component app)
        {
            if (!_cfgPhoneFallback.Value || app == null) return;
            try
            {
                Type fontType = AccessTools.TypeByName("TMPro.TMP_FontAsset");
                Type textType = AccessTools.TypeByName("TMPro.TMP_Text");
                if (fontType == null || textType == null)
                {
                    Logger.LogWarning("[BMA+] TextMeshPro types not found, phone font fallback skipped.");
                    return;
                }

                var targets = new List<UnityEngine.Object>();
                Component[] texts = app.GetComponentsInChildren(textType, true);
                foreach (var text in texts)
                {
                    var font = GetMember(text, "font") as UnityEngine.Object;
                    if (font != null) targets.Add(font);
                }
                foreach (var font in Resources.FindObjectsOfTypeAll(fontType))
                    if (font != null && font.name.IndexOf("POLYESTER", StringComparison.OrdinalIgnoreCase) >= 0) targets.Add(font);
                targets = targets.Distinct()
                    .Where(f => !_patchedFonts.Contains(f) && !_fallbackAssets.Contains(f)).ToList();
                if (targets.Count == 0) return;
                if (!_fallbackBuilt) BuildFallbackFonts(fontType, targets[0]);
                if (_fallbackAssets.Count == 0) return;
                foreach (var target in targets)
                {
                    IList table = GetFallbackTable(target, true);
                    if (table == null) continue;
                    foreach (var asset in _fallbackAssets)
                        if (fontType.IsInstanceOfType(asset) && !table.Contains(asset)) table.Add(asset);
                    _patchedFonts.Add(target);
                    Logger.LogInfo($"[BMA+] Added fallback fonts to '{target.name}'.");
                }

                // Redraw text already showing squares
                foreach (var text in texts)
                    AccessTools.Method(text.GetType(), "SetAllDirty", Type.EmptyTypes)?.Invoke(text, null);
            }
            catch (Exception ex)
            {
                Logger.LogWarning($"[BMA+] Phone font fallback failed: {ex}");
            }
        }

        private void BuildFallbackFonts(Type fontType, UnityEngine.Object baseFont)
        {
            _fallbackBuilt = true;
            string[] paths = Font.GetPathsToOSFonts() ?? new string[0];
            var baseMaterial = GetMember(baseFont, "material") as Material;
            var creators = fontType.GetMethods(BindingFlags.Public | BindingFlags.Static)
                                   .Where(m => m.Name == "CreateFontAsset").ToList();
            // Newer TextMeshPro loads from a file path, older versions need a Font object
            MethodInfo fromPath = creators.FirstOrDefault(m =>
            {
                var p = m.GetParameters();
                return p.Length == 7 && p[0].ParameterType == typeof(string) && p[1].ParameterType == typeof(int);
            });
            MethodInfo fromFont = creators.FirstOrDefault(m =>
            {
                var p = m.GetParameters();
                return p.Length == 1 && p[0].ParameterType == typeof(Font);
            });
            foreach (string wanted in (_cfgPhoneFallbackFiles.Value ?? string.Empty).Split(','))
            {
                string file = wanted.Trim();
                if (file.Length == 0) continue;
                string path = paths.FirstOrDefault(p => string.Equals(Path.GetFileName(p), file, StringComparison.OrdinalIgnoreCase));
                if (path == null) continue;
                try
                {
                    UnityEngine.Object asset = null;
                    Font source = null;
                    if (fromPath != null)
                    {
                        object renderMode = Enum.Parse(fromPath.GetParameters()[4].ParameterType, "SDFAA");
                        asset = fromPath.Invoke(null, new object[] { path, 0, 90, 9, renderMode, 1024, 1024 }) as UnityEngine.Object;
                    }
                    if (asset == null && fromFont != null)
                    {
                        source = new Font(path);
                        asset = fromFont.Invoke(null, new object[] { source }) as UnityEngine.Object;
                    }

                    if (asset == null)
                    {
                        if (source != null) Destroy(source);
                        Logger.LogWarning($"[BMA+] TextMeshPro could not use font file '{file}'.");
                        continue;
                    }

                    asset.name = "BMA_Fallback_" + Path.GetFileNameWithoutExtension(file);

                    // Survive stage loads and use a shader the game includes
                    var material = GetMember(asset, "material") as Material;
                    if (material != null && baseMaterial != null) material.shader = baseMaterial.shader;
                    if (material != null) material.hideFlags = HideFlags.HideAndDontSave;
                    var atlases = GetMember(asset, "atlasTextures") as Texture2D[];
                    if (atlases != null)
                        foreach (var atlas in atlases)
                            if (atlas != null) atlas.hideFlags = HideFlags.HideAndDontSave;
                    if (source != null)
                    {
                        source.hideFlags = HideFlags.HideAndDontSave;
                        _fallbackAssets.Add(source);
                    }
                    asset.hideFlags = HideFlags.HideAndDontSave;
                    _fallbackAssets.Add(asset);
                    Logger.LogInfo($"[BMA+] Created phone fallback font from '{file}'.");
                }
                catch (Exception ex)
                {
                    Logger.LogWarning($"[BMA+] Could not create a fallback font from '{file}': {(ex.InnerException ?? ex).Message}");
                }
            }

            if (_fallbackAssets.Count == 0)
                Logger.LogWarning("[BMA+] No phone fallback font could be created, missing characters will stay as squares.");
        }

        private static object GetMember(object target, string name)
        {
            if (target == null) return null;
            PropertyInfo property = AccessTools.Property(target.GetType(), name);
            if (property != null) return property.GetValue(target, null);
            FieldInfo field = AccessTools.Field(target.GetType(), name);
            return field != null ? field.GetValue(target) : null;
        }

        private static IList GetFallbackTable(object font, bool create)
        {
            // Member name differs between TextMeshPro versions
            foreach (string name in new[] { "fallbackFontAssetTable", "fallbackFontAssets" })
            {
                PropertyInfo property = AccessTools.Property(font.GetType(), name);
                if (property == null) continue;
                var table = property.GetValue(font, null) as IList;
                if (table == null && create && property.CanWrite)
                {
                    table = Activator.CreateInstance(property.PropertyType) as IList;
                    property.SetValue(font, table, null);
                }
                return table;
            }
            return null;
        }

        private void RemovePhoneFontFallback()
        {
            foreach (var font in _patchedFonts)
            {
                if (font == null) continue;
                IList table = GetFallbackTable(font, false);
                if (table == null) continue;
                foreach (var asset in _fallbackAssets)
                    if (table.Contains(asset)) table.Remove(asset);
            }
            foreach (var asset in _fallbackAssets)
                if (asset != null) Destroy(asset);
            _patchedFonts.Clear();
            _fallbackAssets.Clear();
            _fallbackBuilt = false;
        }

        // Harmony hooks (resolved by name, a mismatch logs a warning instead of crashing)
        private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static |
                                          BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;

        private void ApplyPatches()
        {
            var ensurePre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.EnsurePrefix));
            var windowPost = new HarmonyMethod(typeof(Hooks), nameof(Hooks.WindowPostfix));
            var injectPost = new HarmonyMethod(typeof(Hooks), nameof(Hooks.InjectPostfix));
            var injectPre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.InjectPrefix));
            var playGuardPre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.PlayGuardPrefix)) { priority = HarmonyLib.Priority.First };

            // Track about to be buffered / played: load it now
            Hook("Reptile.MusicPlayerBuffer", new[] { "BufferMusicTrack", "BufferTrackAtIndex" }, ensurePre, null);
            Hook("Reptile.MusicPlayer", new[] { "PlayTrack", "PlayNext", "PlayPrevious", "ForcePlaySelectedTrack", "PlayFrom" }, ensurePre, null);

            // Reselecting the playing song must not restart it; every void play/select/buffer method
            // taking a track or index is guarded since the phone may use a different route
            HookPlayGuard("Reptile.MusicPlayer", playGuardPre);
            HookPlayGuard("Reptile.MusicTrackQueue", playGuardPre);
            HookPlayGuard("Reptile.MusicPlayerBuffer", playGuardPre);

            // ...nor pause it
            var pauseGuardPre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.PauseGuardPrefix)) { priority = HarmonyLib.Priority.First };
            HookPauseGuard("Reptile.MusicPlayer", pauseGuardPre);
            HookPauseGuard("Reptile.AudioManager", pauseGuardPre);

            // A paused song is not treated as finished
            var pausedNextPre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.PausedNextPrefix)) { priority = HarmonyLib.Priority.First };
            Hook("Reptile.MusicPlayer", new[] { "PlayNext" }, pausedNextPre, null);

            // Lift the unfocused-window check
            HookFocusCheck("Reptile.MusicPlayer", new[] { "Update", "UpdateMusicPlayer", "UpdateIsPlayingMusic" });

            // Queue advanced: load current/next, prefetch the following one
            Hook("Reptile.MusicTrackQueue", new[] { "SelectNextTrack", "EvaluateNextTrack" }, null, windowPost);

            // Queue rebuilt for a stage: put the custom tracks back
            Hook("Reptile.MusicPlayer", new[] { "RefreshMusicQueueForStage", "UpdateMusicQueueForStage" }, null, injectPost);
            Hook("Reptile.MusicTrackQueue", new[] { "RefreshMusicQueueForStage", "UpdateMusicQueueForStage" }, null, injectPost);

            // Phone music app opened: update the list before it builds its UI
            Hook("Reptile.Phone.AppMusicPlayer", new[] { "OnAppInit", "OnAppEnable" }, injectPre, null);

            // Now Playing: phone D-pad input
            _musicAppType = AccessTools.TypeByName("Reptile.Phone.AppMusicPlayer");
            _trackButtonType = AccessTools.TypeByName("Reptile.Phone.MusicPlayerTrackButton");
            if (_musicAppType == null)
            {
                Logger.LogWarning("[BMA+] Type not found: Reptile.Phone.AppMusicPlayer (Now Playing screen disabled)");
                return;
            }

            // Song list track buttons get cover artwork
            var buttonPost = new HarmonyMethod(typeof(Hooks), nameof(Hooks.ButtonPostfix));
            Hook("Reptile.Phone.MusicPlayerTrackButton", new[] { "SetContent", "ConstantUpdate" }, null, buttonPost);
            var rightPre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.RightPrefix));
            var rightPost = new HarmonyMethod(typeof(Hooks), nameof(Hooks.RightPostfix));
            var leftReleasePre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.LeftReleasePrefix)) { priority = HarmonyLib.Priority.First };
            var blockPre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.BlockPrefix)) { priority = HarmonyLib.Priority.First };
            var volumePre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.VolumePrefix)) { priority = HarmonyLib.Priority.First };
            var lifePre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.LifecyclePrefix));
            var deckBBlockPre = new HarmonyMethod(typeof(Hooks), nameof(Hooks.DeckBOnlyBlockPrefix)) { priority = HarmonyLib.Priority.First };
            _hasReleaseRight = AccessTools.Method(_musicAppType, "OnReleaseRight", Type.EmptyTypes) != null;
            HookApp(_musicAppType, new[] { "OnPressRight", "OnReleaseRight" }, rightPre, rightPost);
            HookApp(_musicAppType, new[] { "OnReleaseLeft" }, leftReleasePre, null);
            HookApp(_musicAppType, new[]
            {
                "OnPressLeft", "OnHoldLeft", "OnReleaseUp", "OnReleaseDown"
            }, blockPre, null);
            // D-pad up/down on Now Playing changes the volume
            HookApp(_musicAppType, new[]
            {
                "OnPressUp", "OnPressDown", "OnHoldUp", "OnHoldDown"
            }, volumePre, null);
            HookApp(_musicAppType, new[] { "OnAppDisable", "OnAppEnable" }, lifePre, null);
            // Held "right" must not reach deck A while deck B has the D-pad (optional method)
            HookApp(_musicAppType, new[] { "OnHoldRight" }, deckBBlockPre, null, true);
        }

        private void Hook(string typeName, string[] methods, HarmonyMethod pre, HarmonyMethod post)
        {
            var type = AccessTools.TypeByName(typeName);
            if (type == null)
            {
                Logger.LogWarning($"[BMA+] Type not found: {typeName}");
                return;
            }

            foreach (string name in methods)
            {
                var found = type.GetMethods(All).Where(m => m.Name == name && !m.IsAbstract).ToList();
                if (found.Count == 0) continue; // optional names, silent
                foreach (var mi in found)
                {
                    try
                    {
                        _harmony.Patch(mi, pre, post);
                        Logger.LogInfo($"[BMA+] Hooked {typeName}.{name}");
                    }
                    catch (Exception e)
                    {
                        Logger.LogWarning($"[BMA+] Could not hook {typeName}.{name}: {e.Message}");
                    }
                }
            }
        }

        // Rewrites Application.isFocused checks in the given methods so they pass while unfocused
        private void HookFocusCheck(string typeName, string[] methods)
        {
            var type = AccessTools.TypeByName(typeName);
            if (type == null)
            {
                Logger.LogWarning($"[BMA+] Type not found: {typeName} (background playback not applied)");
                return;
            }

            var transpiler = new HarmonyMethod(typeof(Hooks), nameof(Hooks.FocusTranspiler));
            _focusChecksReplaced = 0;
            foreach (var mi in type.GetMethods(All).Where(m => methods.Contains(m.Name) && !m.IsAbstract))
            {
                try { _harmony.Patch(mi, transpiler: transpiler); }
                catch (Exception e) { Logger.LogWarning($"[BMA+] Could not patch {typeName}.{mi.Name}: {e.Message}"); }
            }

            if (_focusChecksReplaced > 0)
                Logger.LogInfo($"[BMA+] Background playback enabled ({_focusChecksReplaced} focus check(s) replaced).");
            else
                Logger.LogWarning("[BMA+] No focus check found in the music player, background playback not applied.");
        }

        private static int _focusChecksReplaced;

        // Guards void methods named play/select/buffer/start that take a MusicTrack or int,
        // so selecting the already playing song is dropped wherever the phone routes it
        private void HookPlayGuard(string typeName, HarmonyMethod guard)
        {
            var type = AccessTools.TypeByName(typeName);
            if (type == null) return;
            foreach (var mi in type.GetMethods(All))
            {
                try
                {
                    if (mi.IsAbstract || mi.IsGenericMethod || mi.IsSpecialName || mi.ReturnType != typeof(void)) continue;
                    string n = mi.Name;
                    bool nameOk = n.IndexOf("Play", StringComparison.OrdinalIgnoreCase) >= 0
                               || n.IndexOf("Select", StringComparison.OrdinalIgnoreCase) >= 0
                               || n.IndexOf("Buffer", StringComparison.OrdinalIgnoreCase) >= 0
                               || n.IndexOf("Start", StringComparison.OrdinalIgnoreCase) >= 0;
                    if (!nameOk) continue;

                    // Clean-up and pause methods are not play requests
                    if (new[] { "Unbuffer", "Remove", "Clear", "Stop", "Pause" }
                        .Any(w => n.IndexOf(w, StringComparison.OrdinalIgnoreCase) >= 0)) continue;
                    if (!mi.GetParameters().Any(pr => pr.ParameterType == typeof(MusicTrack) || pr.ParameterType == typeof(int))) continue;
                    _harmony.Patch(mi, guard, null);
                    Logger.LogInfo($"[BMA+] Guarded {typeName}.{n}");
                }
                catch (Exception e)
                {
                    Logger.LogWarning($"[BMA+] Could not guard {typeName}.{mi.Name}: {e.Message}");
                }
            }
        }

        // Guards void pause methods so the song is not paused during a reselect; logs method names for debugging
        private void HookPauseGuard(string typeName, HarmonyMethod guard)
        {
            var type = AccessTools.TypeByName(typeName);
            if (type == null) return;
            var methods = type.GetMethods(All);
            Logger.LogInfo($"[BMA+] Methods of {typeName}: {string.Join(", ", methods.Select(m => m.Name).Distinct().ToArray())}");
            bool musicOnly = typeName.EndsWith("AudioManager", StringComparison.Ordinal);
            foreach (var mi in methods)
            {
                try
                {
                    if (mi.IsAbstract || mi.IsGenericMethod || mi.ReturnType != typeof(void)) continue;
                    string n = mi.Name;
                    if (n.IndexOf("Pause", StringComparison.OrdinalIgnoreCase) < 0
                        || n.IndexOf("Unpause", StringComparison.OrdinalIgnoreCase) >= 0) continue;
                    if (musicOnly && n.IndexOf("Music", StringComparison.OrdinalIgnoreCase) < 0) continue;
                    _harmony.Patch(mi, guard, null);
                    Logger.LogInfo($"[BMA+] Pause guard on {typeName}.{n}");
                }
                catch (Exception e)
                {
                    Logger.LogWarning($"[BMA+] Could not guard {typeName}.{mi.Name}: {e.Message}");
                }
            }
        }

        // Hooks the most derived parameterless method with this name, walking up the base classes
        // (D-pad handlers are virtual on App); hook methods check the instance is the music app
        private void HookApp(Type type, string[] methods, HarmonyMethod pre, HarmonyMethod post, bool optional = false)
        {
            foreach (string name in methods)
            {
                MethodInfo mi = null;
                for (Type t = type; t != null && t != typeof(object) && mi == null; t = t.BaseType)
                {
                    mi = t.GetMethods(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)
                          .FirstOrDefault(m => m.Name == name && !m.IsAbstract && m.GetParameters().Length == 0);
                }

                if (mi == null)
                {
                    if (!optional) Logger.LogWarning($"[BMA+] Method not found for Now Playing: {type.Name}.{name}");
                    continue;
                }

                try
                {
                    _harmony.Patch(mi, pre, post);
                    Logger.LogInfo($"[BMA+] Hooked {mi.DeclaringType.Name}.{name} (Now Playing)");
                }
                catch (Exception e)
                {
                    Logger.LogWarning($"[BMA+] Could not hook {mi.DeclaringType.Name}.{name}: {e.Message}");
                }
            }
        }

        private static class Hooks
        {
            public static void EnsurePrefix(MethodBase __originalMethod, object __instance, object[] __args)
            {
                try
                {
                    // Play guard dropped this call: load nothing
                    if (Instance != null && Instance._skipEnsure) return;
                    var hits = new List<Entry>();
                    ParseTracksFromArgs(__args, __instance, hits);

                    // Buffering means the clip gets used up
                    bool consume = __originalMethod != null && __originalMethod.Name.StartsWith("Buffer", StringComparison.Ordinal);
                    foreach (var e in hits) Instance.Ensure(e, consume, __instance);
                    if (hits.Count > 0) Instance.PrefetchNeighbour();
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] EnsurePrefix: {ex}"); }
            }

            public static void WindowPostfix()
            {
                try
                {
                    var list = GetTrackList(out MusicTrackQueue q);
                    if (list == null || q == null) return;
                    int cur = Traverse.Create(q).Field("currentTrackIndex").GetValue<int>();
                    if (cur >= 0 && cur < list.Count && Instance._byTrack.TryGetValue(list[cur], out Entry e))
                        Instance.Ensure(e);
                    Instance.PrefetchNeighbour();
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] WindowPostfix: {ex}"); }
            }

            public static void InjectPostfix()
            {
                try { Instance.InjectIntoQueue(); }
                catch (Exception ex) { Log?.LogError($"[BMA+] InjectPostfix: {ex}"); }
            }

            public static void InjectPrefix()
            {
                try { Instance.InjectIntoQueue(); }
                catch (Exception ex) { Log?.LogError($"[BMA+] InjectPrefix: {ex}"); }
            }

            // Song list artwork hook: runs after SetContent and ConstantUpdate
            public static void ButtonPostfix(object __instance)
            {
                try
                {
                    Instance?.UpdateButtonArt(__instance as Component);
                }
                catch (Exception ex)
                {
                    var p = Instance;
                    if (p != null && !p._btnErrLogged)
                    {
                        p._btnErrLogged = true; // log once
                        Log?.LogError($"[BMA+] ButtonPostfix: {ex}");
                    }
                }
            }

            // Drops requests for the already playing song while the phone's "right" press is handled
            public static bool PlayGuardPrefix(object[] __args)
            {
                try
                {
                    var p = Instance;
                    if (p == null) return true;

                    p._skipEnsure = false;

                    MusicTrack requested = p.ResolveTrackFromArgs(__args);
                    if (requested != null) p._lastRequested = requested;

                    if (p.ReselectGuardActive
                        && requested != null && p._selectStartTrack != null && requested == p._selectStartTrack)
                    {
                        Log?.LogInfo($"[BMA+] '{requested.Title}' is already playing, not restarting it.");
                        p._skipEnsure = true;
                        return false;
                    }
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] PlayGuardPrefix: {ex}"); }
                return true;
            }

            // Drops pauses while a playing song is being reselected
            public static bool PauseGuardPrefix(object[] __args, MethodBase __originalMethod)
            {
                try
                {
                    var p = Instance;
                    if (p == null || !p.ReselectGuardActive) return true;

                    // SetPaused(false) is an un-pause, let it through
                    if (__args != null && __args.Length > 0 && __args[0] is bool b && !b) return true;

                    Log?.LogInfo($"[BMA+] Blocked {__originalMethod?.Name} during song selection.");
                    return false;
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] PauseGuardPrefix: {ex}"); }
                return true;
            }

            // Replaces Application.isFocused inside the music player
            public static bool MusicPlayerMayRun()
            {
                return Application.isFocused || (Instance != null && Instance._cfgPlayInBackground.Value);
            }

            public static IEnumerable<CodeInstruction> FocusTranspiler(IEnumerable<CodeInstruction> instructions)
            {
                MethodInfo focused = AccessTools.PropertyGetter(typeof(Application), nameof(Application.isFocused));
                MethodInfo replacement = AccessTools.Method(typeof(Hooks), nameof(MusicPlayerMayRun));

                foreach (var instruction in instructions)
                {
                    if (instruction.Calls(focused))
                    {
                        instruction.operand = replacement; // same shape, labels kept
                        _focusChecksReplaced++;
                    }
                    yield return instruction;
                }
            }

            // A user-paused song is not advanced
            public static bool PausedNextPrefix()
            {
                var p = Instance;
                return p == null || p._userPaused == null || p.GetCurrentTrack() != p._userPaused;
            }

            // Runs before OnPressRight and OnReleaseRight
            public static bool RightPrefix(object __instance, MethodBase __originalMethod)
            {
                try
                {
                    var p = Instance;
                    if (p == null || !p.IsMusicApp(__instance) || !p._cfgNowPlaying.Value) return true;

                    // Deck B has the D-pad: deck A must not react
                    if (p.DeckBActive)
                    {
                        if (__originalMethod != null && __originalMethod.Name == "OnPressRight")
                            p.HandleDeckBRightPress();
                        p._rightBlocked = true;
                        return false;
                    }

                    // On Now Playing: right pauses/resumes, double press rewinds
                    if (p._npVisible)
                    {
                        if (__originalMethod != null && __originalMethod.Name == "OnPressRight")
                            p.HandleNowPlayingRight();
                        p._rightBlocked = true;
                        return false;
                    }

                    bool release = __originalMethod != null && __originalMethod.Name == "OnReleaseRight";

                    // A release without a press in this app is not a selection
                    if (release && !p._rightPressPending) return true;

                    // Remember what was playing, once per button press
                    if (!release)
                    {
                        p._selectStartTrack = p.GetCurrentTrack();
                        p.CaptureResume(p._selectStartTrack);
                        // A user-paused song counts too
                        p._selectWasPlaying = !string.IsNullOrEmpty(p._resumeClipName)
                            || (p._userPaused != null && p._userPaused == p._selectStartTrack);
                    }
                    p._rightPressPending = !release;

                    p._selecting = true;
                    p._skipEnsure = false;
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] RightPrefix: {ex}"); }
                return true;
            }

            public static void RightPostfix(object __instance, MethodBase __originalMethod)
            {
                try
                {
                    var p = Instance;
                    if (p == null || !p.IsMusicApp(__instance)) return;

                    if (p._rightBlocked)
                    {
                        p._rightBlocked = false;
                        return;
                    }

                    if (!p._selecting) return;
                    p._selecting = false;
                    p._skipEnsure = false;
                    p._guardUntil = Time.unscaledTime + ReselectGuardSeconds;

                    // Open the screen after the app handled the release
                    bool release = __originalMethod != null && __originalMethod.Name == "OnReleaseRight";
                    if (!release && p._hasReleaseRight) return;

                    MusicTrack cur = p.GetCurrentTrack();
                    if (cur != null)
                    {
                        // Selecting the paused song resumes it
                        if (p._userPaused != null && p._userPaused == cur)
                        {
                            p._guardUntil = 0f;
                            p.ResumeUserPause();
                        }

                        // Safety net if the game stopped or restarted the same song
                        if (p._cfgReselectKeepsPlaying.Value && cur == p._selectStartTrack)
                            p.StartResumeWatch(cur);

                        p.OpenNowPlaying(__instance as Component);
                    }
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] RightPostfix: {ex}"); }
            }

            // Releasing left on Now Playing returns to the song list instead of leaving the app
            public static bool LeftReleasePrefix(object __instance)
            {
                try
                {
                    var p = Instance;
                    if (p == null || !p.IsMusicApp(__instance)) return true;

                    // Deck B: back from its Now Playing; on its list the phone's back leaves the app
                    if (p.DeckBActive)
                    {
                        if (p._bNpVisible)
                        {
                            p.CloseDeckBNp();
                            return false;
                        }
                        return true;
                    }

                    if (!p._npVisible) return true;

                    p.CloseNowPlaying();
                    return false;
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] LeftReleasePrefix: {ex}"); }
                return true;
            }

            // The list underneath ignores the D-pad while Now Playing is open
            public static bool BlockPrefix(object __instance, MethodBase __originalMethod)
            {
                try
                {
                    var p = Instance;
                    if (p == null || !p.IsMusicApp(__instance)) return true;

                    if (p.DeckBActive)
                    {
                        string n = __originalMethod != null ? __originalMethod.Name : string.Empty;
                        // Left is only swallowed on deck B's Now Playing, on its list it acts as the phone's back
                        if (n == "OnPressLeft" || n == "OnHoldLeft") return !p._bNpVisible;
                        return false; // up/down releases belong to deck B
                    }

                    if (p._npVisible) return false;
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] BlockPrefix: {ex}"); }
                return true;
            }

            // D-pad up/down changes the volume on Now Playing instead of moving the list
            public static bool VolumePrefix(object __instance, MethodBase __originalMethod)
            {
                try
                {
                    var p = Instance;
                    if (p == null || !p.IsMusicApp(__instance)) return true;

                    string name = __originalMethod != null ? __originalMethod.Name : string.Empty;

                    // Deck B: up/down moves its list or changes its volume
                    if (p.DeckBActive)
                    {
                        p.HandleDeckBVertical(name);
                        return false;
                    }

                    if (!p._npVisible) return true;

                    p.HandleVolumeKey(name);
                    return false;
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] VolumePrefix: {ex}"); }
                return true;
            }

            // Only active while deck B has the D-pad
            public static bool DeckBOnlyBlockPrefix(object __instance)
            {
                try
                {
                    var p = Instance;
                    if (p != null && p.IsMusicApp(__instance) && p.DeckBActive) return false;
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] DeckBOnlyBlockPrefix: {ex}"); }
                return true;
            }

            public static void LifecyclePrefix(object __instance, MethodBase __originalMethod)
            {
                try
                {
                    var p = Instance;
                    if (p != null && p.IsMusicApp(__instance))
                    {
                        p._rightPressPending = false;
                        p.CloseNowPlaying();
                        p.ApplyPhoneFontFallback(__instance as Component);

                        bool enable = __originalMethod != null && __originalMethod.Name == "OnAppEnable";
                        p.OnMusicAppLifecycle(__instance as Component, enable);
                    }
                }
                catch (Exception ex) { Log?.LogError($"[BMA+] LifecyclePrefix: {ex}"); }
            }
        }
    }

    // Embedded cover art extraction: mp3/mp2 (ID3v2.2-2.4), flac, ogg vorbis/opus
    internal static class CoverArtReader
    {
        private const int MaxTagBytes = 48 * 1024 * 1024;
        private const int MaxImageBytes = 32 * 1024 * 1024;

        internal static byte[] ReadEmbedded(string path)
        {
            try
            {
                using (var fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite))
                {
                    byte[] magic = new byte[4];
                    if (ReadFully(fs, magic, 4) < 4) return null;

                    if (magic[0] == 'I' && magic[1] == 'D' && magic[2] == '3')
                    {
                        long tagEnd;
                        byte[] img = ReadId3(fs, out tagEnd);
                        if (img != null) return img;

                        // flac with an ID3v2 tag in front
                        if (tagEnd > 0 && tagEnd + 4 <= fs.Length)
                        {
                            fs.Position = tagEnd;
                            byte[] m2 = new byte[4];
                            if (ReadFully(fs, m2, 4) == 4 && m2[0] == 'f' && m2[1] == 'L' && m2[2] == 'a' && m2[3] == 'C')
                                return ReadFlac(fs, tagEnd);
                        }
                        return null;
                    }

                    if (magic[0] == 'f' && magic[1] == 'L' && magic[2] == 'a' && magic[3] == 'C')
                        return ReadFlac(fs, 0);

                    if (magic[0] == 'O' && magic[1] == 'g' && magic[2] == 'g' && magic[3] == 'S')
                        return ReadOgg(fs);
                }
            }
            catch { }
            return null;
        }

        // Helpers
        internal static int ReadFully(Stream s, byte[] buf, int count)
        {
            int total = 0;
            while (total < count)
            {
                int n = s.Read(buf, total, count - total);
                if (n <= 0) break;
                total += n;
            }
            return total;
        }

        internal static int SyncSafe(byte[] b, int o)
        {
            return ((b[o] & 0x7F) << 21) | ((b[o + 1] & 0x7F) << 14) | ((b[o + 2] & 0x7F) << 7) | (b[o + 3] & 0x7F);
        }

        internal static int BE32(byte[] b, int o)
        {
            return (b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3];
        }

        internal static int LE32(byte[] b, int o)
        {
            return b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24);
        }

        internal static byte[] Deunsync(byte[] d, int offset, int count)
        {
            var o = new byte[count];
            int n = 0;
            for (int i = 0; i < count; i++)
            {
                byte b = d[offset + i];
                o[n++] = b;
                if (b == 0xFF && i + 1 < count && d[offset + i + 1] == 0x00) i++;
            }
            var r = new byte[n];
            Buffer.BlockCopy(o, 0, r, 0, n);
            return r;
        }

        // ID3v2
        private static byte[] ReadId3(Stream s, out long tagEnd)
        {
            tagEnd = 0;
            s.Position = 0;

            byte[] h = new byte[10];
            if (ReadFully(s, h, 10) < 10) return null;

            int ver = h[3];
            int flags = h[5];
            int size = SyncSafe(h, 6);
            tagEnd = 10L + size;

            if (ver < 2 || ver > 4 || size <= 0 || size > MaxTagBytes) return null;
            if (ver == 2 && (flags & 0x40) != 0) return null; // compressed v2.2 tag

            byte[] tag = new byte[size];
            int len = ReadFully(s, tag, size);
            if (len <= 10) return null;

            if (ver < 4 && (flags & 0x80) != 0)
            {
                tag = Deunsync(tag, 0, len);
                len = tag.Length;
            }

            int pos = 0;
            if ((flags & 0x40) != 0 && ver >= 3 && len >= 4)
            {
                int ext = ver == 3 ? BE32(tag, 0) + 4 : SyncSafe(tag, 0);
                if (ext < 0 || ext > len) return null;
                pos = ext;
            }

            int idLen = ver == 2 ? 3 : 4;
            int hdrLen = ver == 2 ? 6 : 10;
            byte[] best = null;

            while (pos + hdrLen <= len)
            {
                if (tag[pos] == 0) break; // padding

                string id = System.Text.Encoding.ASCII.GetString(tag, pos, idLen);
                int fsize;
                int fflags = 0;

                if (ver == 2)
                {
                    fsize = (tag[pos + 3] << 16) | (tag[pos + 4] << 8) | tag[pos + 5];
                }
                else if (ver == 3)
                {
                    fsize = BE32(tag, pos + 4);
                    fflags = (tag[pos + 8] << 8) | tag[pos + 9];
                }
                else
                {
                    fsize = SyncSafe(tag, pos + 4);
                    fflags = (tag[pos + 8] << 8) | tag[pos + 9];
                }

                pos += hdrLen;
                if (fsize <= 0 || fsize < 0 || pos + fsize > len) break;

                if (id == "APIC" || id == "PIC")
                {
                    int f = fflags & 0xFF;
                    int offset = 0;
                    bool skip = false;
                    bool unsync = false;

                    if (ver == 3)
                    {
                        if ((f & 0xC0) != 0) skip = true;      // compressed / encrypted
                        if ((f & 0x20) != 0) offset += 1;      // group id
                    }
                    else if (ver == 4)
                    {
                        if ((f & 0x0C) != 0) skip = true;      // compressed / encrypted
                        if ((f & 0x40) != 0) offset += 1;      // group id
                        if ((f & 0x01) != 0) offset += 4;      // data length indicator
                        if ((f & 0x02) != 0) unsync = true;
                    }

                    if (!skip && offset < fsize)
                    {
                        byte[] fd = new byte[fsize - offset];
                        Buffer.BlockCopy(tag, pos + offset, fd, 0, fd.Length);
                        if (unsync) fd = Deunsync(fd, 0, fd.Length);

                        int pt;
                        byte[] img;
                        if (ParseApic(fd, ver == 2, out pt, out img))
                        {
                            if (pt == 3) return img;       // front cover
                            if (best == null) best = img;
                        }
                    }
                }

                pos += fsize;
            }

            return best;
        }

        private static bool ParseApic(byte[] d, bool v22, out int picType, out byte[] img)
        {
            picType = -1;
            img = null;
            if (d.Length < 6) return false;

            int enc = d[0];
            int p = 1;

            if (v22)
            {
                p += 3; // 3 char image format
            }
            else
            {
                while (p < d.Length && d[p] != 0) p++; // mime type
                p++;
            }

            if (p >= d.Length) return false;
            picType = d[p];
            p++;

            // Description, terminator depends on encoding
            if (enc == 0 || enc == 3)
            {
                while (p < d.Length && d[p] != 0) p++;
                p++;
            }
            else
            {
                while (p + 1 < d.Length && !(d[p] == 0 && d[p + 1] == 0)) p += 2;
                p += 2;
            }

            if (p >= d.Length) return false;
            int n = d.Length - p;
            if (n < 8 || n > MaxImageBytes) return false;

            img = new byte[n];
            Buffer.BlockCopy(d, p, img, 0, n);
            return true;
        }

        // FLAC
        private static byte[] ReadFlac(Stream s, long start)
        {
            s.Position = start;

            byte[] m = new byte[4];
            if (ReadFully(s, m, 4) < 4 || m[0] != 'f' || m[1] != 'L' || m[2] != 'a' || m[3] != 'C') return null;

            byte[] best = null;

            for (int guard = 0; guard < 512; guard++)
            {
                int b = s.ReadByte();
                if (b < 0) break;

                bool last = (b & 0x80) != 0;
                int type = b & 0x7F;

                byte[] l = new byte[3];
                if (ReadFully(s, l, 3) < 3) break;
                int len = (l[0] << 16) | (l[1] << 8) | l[2];

                if (type == 6 && len > 32 && len <= MaxImageBytes + 4096)
                {
                    byte[] blk = new byte[len];
                    if (ReadFully(s, blk, len) < len) break;

                    int pt;
                    byte[] img;
                    if (ParseFlacPicture(blk, out pt, out img))
                    {
                        if (pt == 3) return img;
                        if (best == null) best = img;
                    }
                }
                else
                {
                    s.Seek(len, SeekOrigin.Current);
                }

                if (last) break;
            }

            return best;
        }

        // METADATA_BLOCK_PICTURE layout (also used by Ogg comments)
        private static bool ParseFlacPicture(byte[] blk, out int picType, out byte[] img)
        {
            picType = -1;
            img = null;

            int p = 0;
            if (p + 4 > blk.Length) return false;
            picType = BE32(blk, p); p += 4;

            if (p + 4 > blk.Length) return false;
            int mimeLen = BE32(blk, p); p += 4;
            if (mimeLen < 0 || p + mimeLen > blk.Length) return false;
            p += mimeLen;

            if (p + 4 > blk.Length) return false;
            int descLen = BE32(blk, p); p += 4;
            if (descLen < 0 || p + descLen > blk.Length) return false;
            p += descLen;

            p += 16; // width, height, depth, indexed colors
            if (p + 4 > blk.Length) return false;
            int dataLen = BE32(blk, p); p += 4;
            if (dataLen <= 0 || dataLen > MaxImageBytes || p + dataLen > blk.Length) return false;

            img = new byte[dataLen];
            Buffer.BlockCopy(blk, p, img, 0, dataLen);
            return true;
        }

        // Ogg Vorbis / Opus
        private static byte[] ReadOgg(Stream s)
        {
            byte[] packet = ReadOggCommentPacket(s);
            return packet != null ? ParseVorbisComments(packet) : null;
        }

        // Second packet of the stream holds the comments (tags and cover)
        internal static byte[] ReadOggCommentPacket(Stream s)
        {
            s.Position = 0;

            var packet = new MemoryStream();
            int packetIndex = 0;
            long total = 0;
            byte[] hdr = new byte[27];

            while (total < MaxTagBytes)
            {
                if (ReadFully(s, hdr, 27) < 27) break;
                if (hdr[0] != 'O' || hdr[1] != 'g' || hdr[2] != 'g' || hdr[3] != 'S') break;

                int segCount = hdr[26];
                byte[] segs = new byte[segCount];
                if (ReadFully(s, segs, segCount) < segCount) break;

                for (int i = 0; i < segCount; i++)
                {
                    int lace = segs[i];

                    if (packetIndex == 1)
                    {
                        byte[] buf = new byte[lace];
                        if (ReadFully(s, buf, lace) < lace) return null;
                        packet.Write(buf, 0, lace);
                    }
                    else
                    {
                        s.Seek(lace, SeekOrigin.Current);
                    }
                    total += lace;

                    if (lace < 255)
                    {
                        packetIndex++;
                        if (packetIndex == 2) return packet.ToArray();
                    }
                }
            }

            return null;
        }

        private static byte[] ParseVorbisComments(byte[] p)
        {
            int len = p.Length;
            int pos;

            if (len > 8 && p[0] == 0x03 && p[1] == 'v' && p[2] == 'o' && p[3] == 'r' && p[4] == 'b' && p[5] == 'i' && p[6] == 's')
                pos = 7;
            else if (len > 8 && p[0] == 'O' && p[1] == 'p' && p[2] == 'u' && p[3] == 's' && p[4] == 'T' && p[5] == 'a' && p[6] == 'g' && p[7] == 's')
                pos = 8;
            else
                return null;

            if (pos + 4 > len) return null;
            int vendor = LE32(p, pos); pos += 4;
            if (vendor < 0 || pos + vendor > len) return null;
            pos += vendor;

            if (pos + 4 > len) return null;
            int count = LE32(p, pos); pos += 4;

            byte[] best = null;

            for (int i = 0; i < count && pos + 4 <= len; i++)
            {
                int l = LE32(p, pos); pos += 4;
                if (l < 0 || pos + l > len) break;

                string comment = System.Text.Encoding.UTF8.GetString(p, pos, l);
                pos += l;

                int eq = comment.IndexOf('=');
                if (eq <= 0) continue;

                string key = comment.Substring(0, eq);
                bool isPicture = key.Equals("METADATA_BLOCK_PICTURE", StringComparison.OrdinalIgnoreCase);
                bool isLegacy = key.Equals("COVERART", StringComparison.OrdinalIgnoreCase);
                if (!isPicture && !isLegacy) continue;

                try
                {
                    byte[] raw = Convert.FromBase64String(comment.Substring(eq + 1));

                    if (isLegacy)
                    {
                        if (best == null && raw.Length > 8) best = raw;
                        continue;
                    }

                    int pt;
                    byte[] img;
                    if (ParseFlacPicture(raw, out pt, out img))
                    {
                        if (pt == 3) return img;
                        if (best == null) best = img;
                    }
                }
                catch { }
            }

            return best;
        }
    }

    // Title, artist and album from file tags: mp3/mp2 (ID3v2, ID3v1), flac and ogg (Vorbis comments),
    // wav (INFO or ID3 chunk), aiff (ID3 chunk or NAME/AUTH)
    internal class SongTags
    {
        public string Title;
        public string Artist;
        public string Album;
        public bool ReadFailed;
    }

    internal static class TagReader
    {
        private const int MaxBlockBytes = 48 * 1024 * 1024;

        internal static SongTags Read(string path)
        {
            var tags = new SongTags();
            try
            {
                using (var fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite))
                {
                    byte[] m = new byte[12];
                    int n = CoverArtReader.ReadFully(fs, m, 12);
                    if (n < 4) return tags;
                    string magic = Ascii(m, 0, 4);

                    if (magic.StartsWith("ID3", StringComparison.Ordinal))
                    {
                        long end = ReadId3(fs, 0, tags);
                        // flac with an ID3v2 tag in front
                        if (end > 0) ReadFlac(fs, end, tags);
                    }
                    else if (magic == "fLaC") ReadFlac(fs, 0, tags);
                    else if (magic == "OggS")
                    {
                        fs.Position = 0;
                        byte[] p = CoverArtReader.ReadOggCommentPacket(fs);
                        if (p != null && p.Length > 8)
                            ReadComments(p, p[0] == 0x03 ? 7 : 8, tags);
                    }
                    else if (n == 12 && magic == "RIFF" && Ascii(m, 8, 4) == "WAVE") ReadChunks(fs, false, tags);
                    else if (n == 12 && magic == "FORM" && Ascii(m, 8, 3) == "AIF") ReadChunks(fs, true, tags);

                    string ext = Path.GetExtension(path).ToLowerInvariant();
                    if (ext == ".mp3" || ext == ".mp2") ReadId3v1(fs, tags);
                }
            }
            catch (IOException) { tags.ReadFailed = true; }
            catch { }
            return tags;
        }

        private static string Ascii(byte[] b, int offset, int count)
        {
            return System.Text.Encoding.ASCII.GetString(b, offset, count);
        }

        // Keeps the first non-empty value found
        private static void Set(ref string field, string value)
        {
            if (!string.IsNullOrEmpty(field) || value == null) return;
            value = value.Trim(' ', '\0', '\r', '\n', '\t', '\uFEFF');
            if (value.Length > 0) field = value;
        }

        // Text without a declared encoding: UTF-8 if valid, otherwise Latin-1
        private static string Decode(byte[] b, int offset, int count)
        {
            try { return new System.Text.UTF8Encoding(false, true).GetString(b, offset, count); }
            catch (ArgumentException) { return System.Text.Encoding.GetEncoding(28591).GetString(b, offset, count); }
        }

        // ID3v2
        private static long ReadId3(Stream s, long start, SongTags tags)
        {
            s.Position = start;
            byte[] h = new byte[10];
            if (CoverArtReader.ReadFully(s, h, 10) < 10 || h[0] != 'I' || h[1] != 'D' || h[2] != '3') return 0;

            int ver = h[3];
            int flags = h[5];
            int size = CoverArtReader.SyncSafe(h, 6);
            long end = start + 10L + size;
            if (ver < 2 || ver > 4 || size <= 0 || size > MaxBlockBytes) return end;
            if (ver == 2 && (flags & 0x40) != 0) return end; // compressed v2.2 tag

            byte[] tag = new byte[size];
            int len = CoverArtReader.ReadFully(s, tag, size);
            if (ver < 4 && (flags & 0x80) != 0)
            {
                tag = CoverArtReader.Deunsync(tag, 0, len);
                len = tag.Length;
            }

            int pos = 0;
            if ((flags & 0x40) != 0 && ver >= 3 && len >= 4)
            {
                pos = ver == 3 ? CoverArtReader.BE32(tag, 0) + 4 : CoverArtReader.SyncSafe(tag, 0);
                if (pos < 0 || pos > len) return end;
            }

            int idLen = ver == 2 ? 3 : 4;
            int hdrLen = ver == 2 ? 6 : 10;

            while (pos + hdrLen <= len && tag[pos] != 0)
            {
                string id = Ascii(tag, pos, idLen);
                int fsize = ver == 2 ? (tag[pos + 3] << 16) | (tag[pos + 4] << 8) | tag[pos + 5]
                          : ver == 3 ? CoverArtReader.BE32(tag, pos + 4)
                          : CoverArtReader.SyncSafe(tag, pos + 4);
                int f = ver == 2 ? 0 : tag[pos + 9];

                pos += hdrLen;
                if (fsize <= 0 || fsize > len - pos) break;

                bool isTitle = id == "TIT2" || id == "TT2";
                bool isArtist = id == "TPE1" || id == "TP1";
                bool isAlbum = id == "TALB" || id == "TAL";

                bool packed = (ver == 3 && (f & 0xC0) != 0) || (ver == 4 && (f & 0x0C) != 0);
                if ((isTitle || isArtist || isAlbum) && !packed)
                {
                    int skip = 0;
                    if (ver == 3 && (f & 0x20) != 0) skip = 1;
                    if (ver == 4 && (f & 0x40) != 0) skip += 1;
                    if (ver == 4 && (f & 0x01) != 0) skip += 4;

                    if (skip < fsize)
                    {
                        byte[] d = new byte[fsize - skip];
                        Buffer.BlockCopy(tag, pos + skip, d, 0, d.Length);
                        if (ver == 4 && ((f & 0x02) != 0 || (flags & 0x80) != 0))
                            d = CoverArtReader.Deunsync(d, 0, d.Length);

                        string text = TextFrame(d);
                        if (isTitle) Set(ref tags.Title, text);
                        else if (isArtist) Set(ref tags.Artist, text);
                        else Set(ref tags.Album, text);
                    }
                }

                pos += fsize;
            }

            return end;
        }

        private static string TextFrame(byte[] d)
        {
            if (d.Length < 2) return null;
            int enc = d[0];
            int offset = 1;
            int count = d.Length - 1;
            string text;

            if (enc == 1 || enc == 2)
            {
                bool bigEndian = enc == 2;
                if (count >= 2 && d[1] == 0xFE && d[2] == 0xFF) { bigEndian = true; offset += 2; count -= 2; }
                else if (count >= 2 && d[1] == 0xFF && d[2] == 0xFE) { bigEndian = false; offset += 2; count -= 2; }

                var utf16 = bigEndian ? System.Text.Encoding.BigEndianUnicode : System.Text.Encoding.Unicode;
                text = utf16.GetString(d, offset, count - count % 2);
            }
            else text = Decode(d, offset, count);

            // Multiple values (several artists) are separated by a null character
            string[] values = text.Split(new[] { '\0' }, StringSplitOptions.RemoveEmptyEntries)
                .Select(v => v.Trim(' ', '\uFEFF'))
                .Where(v => v.Length > 0)
                .ToArray();
            return string.Join(", ", values);
        }

        // ID3v1, last 128 bytes, only fills what is missing
        private static void ReadId3v1(Stream s, SongTags tags)
        {
            if (s.Length < 128) return;
            s.Position = s.Length - 128;
            byte[] b = new byte[128];
            if (CoverArtReader.ReadFully(s, b, 128) < 128 || Ascii(b, 0, 3) != "TAG") return;

            Set(ref tags.Title, FixedText(b, 3, 30));
            Set(ref tags.Artist, FixedText(b, 33, 30));
            Set(ref tags.Album, FixedText(b, 63, 30));
        }

        private static string FixedText(byte[] b, int offset, int max)
        {
            int n = 0;
            while (n < max && b[offset + n] != 0) n++;
            return Decode(b, offset, n);
        }

        // FLAC / Ogg Vorbis comments
        private static void ReadFlac(Stream s, long start, SongTags tags)
        {
            s.Position = start;
            byte[] h = new byte[4];
            if (CoverArtReader.ReadFully(s, h, 4) < 4 || Ascii(h, 0, 4) != "fLaC") return;

            for (int guard = 0; guard < 512; guard++)
            {
                if (CoverArtReader.ReadFully(s, h, 4) < 4) return;
                int len = (h[1] << 16) | (h[2] << 8) | h[3];

                if ((h[0] & 0x7F) == 4)
                {
                    byte[] block = new byte[len];
                    if (CoverArtReader.ReadFully(s, block, len) == len) ReadComments(block, 0, tags);
                    return;
                }

                if ((h[0] & 0x80) != 0) return; // last block
                s.Seek(len, SeekOrigin.Current);
            }
        }

        private static void ReadComments(byte[] p, int pos, SongTags tags)
        {
            if (pos + 4 > p.Length) return;
            int vendor = CoverArtReader.LE32(p, pos); pos += 4;
            if (vendor < 0 || vendor > p.Length - pos) return;
            pos += vendor;

            if (pos + 4 > p.Length) return;
            int count = CoverArtReader.LE32(p, pos); pos += 4;
            var artists = new List<string>();

            for (int i = 0; i < count && pos + 4 <= p.Length; i++)
            {
                int l = CoverArtReader.LE32(p, pos); pos += 4;
                if (l < 0 || l > p.Length - pos) break;

                string c = System.Text.Encoding.UTF8.GetString(p, pos, l);
                pos += l;

                int eq = c.IndexOf('=');
                if (eq <= 0) continue;
                string key = c.Substring(0, eq).ToUpperInvariant();
                string value = c.Substring(eq + 1).Trim();

                if (key == "TITLE") Set(ref tags.Title, value);
                else if (key == "ALBUM") Set(ref tags.Album, value);
                else if (key == "ARTIST" && value.Length > 0) artists.Add(value);
            }

            Set(ref tags.Artist, string.Join(", ", artists.ToArray()));
        }

        // WAV (little endian) / AIFF (big endian) chunks
        private static void ReadChunks(Stream s, bool aiff, SongTags tags)
        {
            long pos = 12;
            byte[] h = new byte[8];
            string name = null, author = null;

            while (pos + 8 <= s.Length)
            {
                s.Position = pos;
                if (CoverArtReader.ReadFully(s, h, 8) < 8) break;
                string id = Ascii(h, 0, 4);
                long len = (uint)(aiff ? CoverArtReader.BE32(h, 4) : CoverArtReader.LE32(h, 4));

                if (id == "id3 " || id == "ID3 ")
                {
                    ReadId3(s, pos + 8, tags);
                }
                else if ((id == "LIST" || id == "NAME" || id == "AUTH") && len > 0 && len <= MaxBlockBytes)
                {
                    byte[] d = new byte[(int)len];
                    int n = CoverArtReader.ReadFully(s, d, d.Length);

                    if (aiff && id == "NAME") name = Decode(d, 0, n);
                    else if (aiff && id == "AUTH") author = Decode(d, 0, n);
                    else if (!aiff && n >= 4 && Ascii(d, 0, 4) == "INFO")
                    {
                        int p = 4;
                        while (p + 8 <= n)
                        {
                            string sub = Ascii(d, p, 4);
                            int l = CoverArtReader.LE32(d, p + 4);
                            p += 8;
                            if (l < 0 || l > n - p) break;

                            if (sub == "INAM") Set(ref tags.Title, FixedText(d, p, l));
                            else if (sub == "IART") Set(ref tags.Artist, FixedText(d, p, l));
                            else if (sub == "IPRD") Set(ref tags.Album, FixedText(d, p, l));
                            p += l + (l & 1);
                        }
                    }
                }

                pos += 8 + len + (len & 1);
            }

            // AIFF text chunks only fill what an ID3 chunk did not
            Set(ref tags.Title, name);
            Set(ref tags.Artist, author);
        }
    }
}