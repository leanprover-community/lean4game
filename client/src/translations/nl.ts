import type { DeepPartialTranslation } from '../utils/DeepPartialTranslation'
import type { en } from './en'

export const nl: DeepPartialTranslation<typeof en> = {
  errorPage: {
    title: 'Oeps!',
    description: 'Er is iets onverwachts gebeurd:',
    createIssue:
      'Maak een issue aan in de <issueLink>GitHub-repository</issueLink>.',
  },
  notFound: {
    title: 'Deze pagina is niet gevonden',
    description:
      '<code>(404)</code> De pagina <code>{{pathname}}</code> lijkt niet te bestaan.',
    createIssue:
      'Als je denkt dat ze wel zou moeten bestaan, maak dan een issue aan in de <issueLink>GitHub-repository</issueLink>.',
  },
  legal: {
    englishBelow: '(Engelse versie hieronder)',
    contact: 'Contact:',
    contactDetails: 'Contactgegevens',
    technicalContact: 'Technisch contact',
    loadError: 'De contactgegevens konden niet worden geladen.',
  },
  impressum: {
    title: 'Colofon',
    legalForm: 'Rechtsvorm:',
    vatId: 'Btw-identificatienummer:',
    vatIdBasis: 'volgens §27a van de Duitse wet op de omzetbelasting',
  },
  privacy: {
    title: 'Privacyverklaring',
    collectedData:
      'Onze server verzamelt metagegevens (zoals IP-adres, browser, voorkeurstaal, besturingssysteem) en de gegevens die de gebruiker in het spel invoert. Die gegevens worden gebruikt om de uitvoer van Lean te berekenen en aan de gebruiker te tonen. De informatie wordt bewaard zolang de gebruiker op onze website blijft en wordt daarna onmiddellijk verwijderd. Daarnaast houdt de server anonieme en geaggregeerde gebruiksstatistieken bij. Die bevatten geen informatie waarmee ze tot individuele personen kunnen worden herleid. We houden ook logs bij om onze software te verbeteren, maar de gegevens daarin zijn geanonimiseerd.',
    browserStorage:
      'We gebruiken geen cookies, maar je voorkeuren en je spelvoortgang worden in de browser opgeslagen als sitegegevens. Je spelvoortgang wordt dus niet op de server bewaard; als je de browseropslag wist, is ze volledig verdwenen.',
    serverLocation: 'Onze server staat in {{location}}.',
  },
  appBar: {
    backToLanding: 'Terug naar de spelkeuze',
    back: 'Terug',
    backToGame: 'Terug naar het speloverzicht',
    backToWorld: 'Terug naar de wereld',
    start: 'Starten',
    home: 'Home',
    previousLevel: 'Vorig level',
    next: 'Volgende',
    nextLevel: 'Volgend level',
    gameInfo: 'Spelinfo',
    gameInfoTitle: 'Spelinfo & credits',
    download: 'Downloaden',
    downloadTitle: 'Voortgang downloaden',
    upload: 'Uploaden',
    uploadTitle: 'Voortgang laden uit JSON',
    erase: 'Wissen',
    eraseTitle: 'Voortgang wissen',
    impressum: 'Colofon',
    privacy: 'Privacyverklaring',
    preferences: 'Voorkeuren',
    github: 'De Lean Game Server op GitHub bekijken',
    openMenu: 'Menu openen',
    closeMenu: 'Menu sluiten',
    openLanguageMenu: 'Taalmenu openen',
    closeLanguageMenu: 'Taalmenu sluiten',
  },
  preferences: {
    title: 'Voorkeuren',
    language: 'Taal',
    languageNote:
      'Als een spel niet in de gekozen taal bestaat, heeft deze instelling geen effect en wordt de standaardtaal van het spel gebruikt.',
    useFlags: 'Talen met landsvlaggen weergeven',
    layout: 'Lay-out',
    layouts: { mobile: 'Mobiel', auto: 'Automatisch', desktop: 'Desktop' },
    showLockedInventory: 'Vergrendelde inventarisitems tonen',
    theme: 'Thema',
    themes: { light: 'Licht', auto: 'Automatisch', dark: 'Donker' },
    browserStorage: 'Browseropslag',
    browserStorageNote: 'Voorkeuren worden in de browseropslag bewaard.',
    reset: 'Standaardwaarden herstellen',
  },
  import: {
    title: 'Een spel importeren',
    description:
      'Een spel moet gepubliceerd zijn als openbare GitHub-repository en een werkende \
      CI-workflow hebben die het spel bouwt en een GitHub-artifact uploadt. Zorg ervoor dat \
      je spel de workflow uit <skeletonLink>GameSkeleton</skeletonLink> gebruikt.',
    owner: 'GitHub-gebruiker',
    repo: 'Repository',
    start: 'Import starten',
    messages: 'Meldingen van de server',
    states: {
      running: 'Bezig met importeren…',
      done: 'De import is voltooid.',
      failed: 'De import is mislukt.',
    },
    invalidName: 'Dit is geen geldige naam van een eigenaar of repository.',
    rateLimited:
      'Dit spel is te vaak geïmporteerd. Probeer het over {{seconds}} s opnieuw.',
    startError: 'De import kon niet worden gestart: {{error}}',
    statusError: 'De status van de import kon niet worden geladen: {{error}}',
  },
  masks: {
    select: 'Kies de interface',
    proof: 'Bewijs',
    checking: 'Het bewijs wordt gecontroleerd…',
    phase: {
      starting: 'Lean wordt gestart…',
      loading: 'De bibliotheken van het spel worden geladen…',
      loadingHint: 'De eerste keer kan dit even duren.',
      checking: 'Het bewijs wordt gecontroleerd…',
    },
    elapsed: '{{seconds}} s',
    transcript: 'Meldingen',
    inserted: "'{{text}}' ingevoegd",
    noGoal: 'Er is geen doel om in te voegen',
    copied: "'{{text}}' naar het klembord gekopieerd",
    copyFailed: "'{{text}}' kon niet naar het klembord worden gekopieerd",
    line: 'Regel {{line}}',
    kinds: {
      error: 'Fout',
      warning: 'Waarschuwing',
      information: 'Informatie',
      introduction: 'Inleiding',
      hint: 'Hint',
      conclusion: 'Afsluiting',
    },
    name_typewriter: 'Typemachine',
    name_raw: 'Broncode',
  },
  layout: {
    openPanel: '{{title}} openen',
    closePanel: '{{title}} sluiten',
  },
  game: {
    introduction: 'Inleiding',
    conclusion: 'Afsluiting',
    chat: 'Chat',
    inventory: 'Inventaris',
  },
  chat: {
    nextHint: 'Volgende hint',
  },
  inventory: {
    symbols: 'Symbolen',
    theorems: 'Stellingen',
    tactics: 'Tactieken',
    definitions: 'Definities',
    notUnlocked: 'Nog niet ontgrendeld',
    notAvailable: 'Niet beschikbaar in dit level',
    insert: "'{{name}}' invoegen",
    close: 'Sluiten',
    unlock: 'Ontgrendel dit item!',
    furtherDetails: 'Meer details',
    provenIn: 'Bewezen in:',
    introducedIn: 'Geïntroduceerd in:',
    mathlibDoc: 'Mathlib-documentatie',
    worldLevel: '{{world}} level {{level}}',
  },
  typewriter: {
    execute: 'Uitvoeren',
    inputPlaceholder: 'Voer een tactiek in',
    retry: 'Opnieuw',
    retryTitle: 'Bewijs vanaf hier opnieuw proberen',
    cancelEdit: 'Bewerken annuleren',
    failedCommand: 'Mislukt commando',
    activeGoal: 'Actief doel',
    goalN: 'Doel {{n}}',
    goal: 'Doel',
    objects: 'Objecten',
    assumptions: 'Aannames',
    theorem: 'Stelling',
    definition: 'Definitie',
    levelCompleted: 'Level voltooid! 🎉',
    goalSolved: 'Tussendoel opgelost! 🎉',
    levelSolved: 'Dit level is al eens met succes opgelost',
    noGoalsLeft: 'geen doelen meer',
    noGoalsLeftDescription:
      'Dit betekent waarschijnlijk dat je het level met waarschuwingen hebt opgelost of dat Lean een parseerfout tegenkwam.',
    startError: 'De Lean-server kon niet worden gestart:',
    checkError: 'Het bewijs kon niet worden gecontroleerd:',
  },
  popup: {
    close: 'Sluiten',
  },
  gameInfo: {
    progressSaving: {
      title: 'Voortgang opslaan',
      description:
        'Het spel bewaart je voortgang in de lokale opslag van je browser. Als je die wist, ben je je voortgang kwijt!<br/>Let op: in de meeste browsers wordt bij het verwijderen van cookies ook de lokale opslag (of "lokale sitegegevens") gewist. Download dus eerst je spelvoortgang!',
    },
    accessibility: {
      title: 'Toegankelijkheid',
      description:
        'Stoot je op drempels die de toegankelijkheid hinderen, neem dan contact met ons op! We doen ons best om zulke drempels zo goed mogelijk weg te werken.',
    },
    development: {
      title: 'Ontwikkeling',
      description:
        'De game-engine is gemaakt door <strong>Alexander Bentkamp</strong> en <strong>Jon Eugster</strong>, onder leiding van <strong>Markus Zibrowius</strong>. De broncode van deze Lean-game-engine is <githubLink>beschikbaar op GitHub</githubLink>. Ondervind je problemen, maak dan een <issueLink>issue op GitHub</issueLink> aan of neem rechtstreeks contact op.',
    },
    funding: {
      title: 'Financiering',
      description:
        'Deze server wordt gehost aan de Heinrich-Heine-Universität Düsseldorf. De leangame-software is ontwikkeld binnen het project <adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>, gefinancierd door het programma <i>Freiraum 2022</i> van de <i>Stichting voor onderwijsinnovatie in het hoger onderwijs</i>. Het lopende onderhoud en de verdere ontwikkeling worden genereus ondersteund door <i>Renaissance Philanthropy</i> via het <i>AI for Math Fund</i>.',
    },
  },
  progress: {
    eraseTitle: 'Voortgang verwijderen?',
    eraseQuestion: 'Wil je je opgeslagen voortgang onherroepelijk verwijderen?',
    deleteLevel: 'Dit level verwijderen',
    deleteWorld: 'Deze wereld verwijderen',
    deleteAll: 'Alles verwijderen',
    deleteAllWarning:
      '<p>Als je alles verwijdert, ben je al je bewijzen en je verzamelde inventaris kwijt! We raden aan om eerst je voortgang te downloaden.</p><p>(Voortgang van andere spellen wordt niet verwijderd.)</p>',
    downloadAndDeleteAll: 'Downloaden & alles verwijderen',
    cancel: 'Annuleren',
    uploadTitle: 'Opgeslagen voortgang uploaden',
    uploadDescription:
      '<p>Kies een JSON-bestand met opgeslagen spelvoortgang om je voortgang te laden.</p><p><strong>Let op:</strong> hiermee wordt je huidige spelvoortgang verwijderd! Overweeg om eerst <downloadLink>je huidige voortgang te downloaden</downloadLink>!</p>',
    selectFile: 'Voortgangsbestand',
    invalidFile: 'Dit is geen geldig voortgangsbestand: {{error}}',
    load: 'Gekozen bestand laden',
  },
  rules: {
    gameRules: 'Spelregels',
    levels: 'levels',
    tactics: 'tactieken',
    locked: 'vergrendeld',
    unlocked: 'ontgrendeld',
    none: 'geen',
    relaxed: 'soepel',
    regular: 'normaal',
    help: '<p>De spelregels bepalen of je levels mag overslaan en of het spel controleert dat je in bewijzen alleen ontgrendelde tactieken en stellingen gebruikt.</p><p>Opmerking: welke tactieken (of stellingen) "ontgrendeld" zijn, hangt af van twee dingen: de minimale verzameling tactieken die nodig is om een level op te lossen, plus alle tactieken die je in een ander level hebt ontgrendeld. Als je dus <code>simp</code> in een level ontgrendelt, kun je die tactiek daarna in elk level gebruiken.</p>',
  },
  landing: {
    title: 'Lean Game Server',
    subtitle:
      'Een verzameling leerspellen voor de bewijsassistent <leanLink>Lean</leanLink> <i>(Lean 4)</i> en de bijbehorende wiskundebibliotheek <mathlibLink>mathlib</mathlibLink>',
    games: {
      loading: 'Spellen worden geladen…',
      error: 'De spellen konden niet worden geladen.',
      none: 'Geen spellen beschikbaar.',
      noneDev:
        'Lokale spellen zijn de mappen naast deze repository die een gebouwd spel bevatten, d.w.z. een `.lake/gamedata/game.json`.',
    },
    tile: {
      prerequisites: 'Voorkennis',
      prerequisitesTitle: 'Wat je moet kennen voor je dit spel speelt.',
      worlds: 'Werelden',
      levels: 'Levels',
      languages: 'Talen',
    },
    overload: {
      title: '⚠️ Hoge serverbelasting',
      message:
        'De server is momenteel zwaar belast, daarom is het starten van nieuwe spellen tijdelijk uitgeschakeld. Probeer het over enkele minuten opnieuw.',
      retry: 'Opnieuw proberen',
    },
    capacity: {
      title: 'Servercapaciteit',
      description:
        'Omdat deze server Lean op machines van onze universiteit draait, is de capaciteit beperkt. We schatten dat onze opstelling ongeveer 50 gelijktijdige spellen vlot aankan, en tot 180 gelijktijdige spellen aan een trager tempo.',
      players: 'Actieve spelers: <strong>{{count}}</strong>',
      memory: 'RAM: <strong>{{value}} %</strong> in gebruik.',
      cpu: 'CPU: <strong>{{value}} %</strong> in gebruik.',
    },
    development: {
      title: 'Ontwikkelingsnotities',
      description:
        'De meeste onderdelen van de spellen en de infrastructuur zijn nog in ontwikkeling. Maak gerust een <issueLink>GitHub-issue</issueLink> aan over problemen die je tegenkomt!',
    },
    newGames: {
      title: 'Nieuwe spellen toevoegen',
      template:
        'Overweeg je om zelf een spel te schrijven, gebruik dan de <skeletonLink>GameSkeleton-repository op GitHub</skeletonLink> als sjabloon en lees <docsLink>How to Create a Game</docsLink>, waarin ook staat hoe je je spel op de server laadt en speelt. Heb je vragen, neem dan gerust contact met ons op.',
      featured:
        'De uitgelichte spellen op deze pagina worden handmatig toegevoegd. Neem contact op en we voegen het jouwe er graag aan toe.',
    },
    funding: {
      title: 'Financiering',
      description:
        'Deze server wordt gehost aan de Heinrich-Heine-Universität Düsseldorf. De leangame-software is ontwikkeld binnen het project <adamLink>ADAM: Anticipating the Digital Age of Mathematics</adamLink>, gefinancierd door het programma <i>Freiraum 2022</i> van de <i>Stichting voor onderwijsinnovatie in het hoger onderwijs</i>. Het lopende onderhoud en de verdere ontwikkeling worden genereus ondersteund door <i>Renaissance Philanthropy</i> via het <i>AI for Math Fund</i>.',
    },
  },
} as const
