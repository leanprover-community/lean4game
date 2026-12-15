# Server

How to run the server on a machine is described in the [setup](setup.md), its architecture in
[development](../development.md#architecture).

## Environment variables

List of environment variables which can be used to modify the server. For example, if you use `pm2`, you can set these
in `ecosystem.config.cjs`.

### Server

| Name                        | Type                          | Description                                                                                                                                                                                                                    | Default                  |
| --------------------------- | ----------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------ |
| `LEANGAME_GITHUB_TOKEN`     | string                        | GitHub token used to download the artifacts of imported games. Required for imports.                                                                                                                                           | –                        |
| `LEANGAME_GITHUB_USER`      | string                        | user agent sent to GitHub . Required for imports.                                                                                                                                                                              | `leangame`               |
| `NODE_ENV`                  | `development` or `production` | `development` is set when started in development mode. It might activate some features only used for development. Most notably, **it disables bubblewrap**!                                                                    | `production`             |
| `NO_BWRAP`                  | boolean                       | starts the Lean server without bubblewrap container. You should provide your own sandbox instead to avoid arbitrary user code being run on your machine!                                                                       | `false`                  |
| `PORT`                      | number                        | port of the server.                                                                                                                                                                                                            | `8000`                   |
| `HOST`                      | string                        | address where the server listens on, e.g. `127.0.0.1` to only accept connections from a reverse proxy on the same machine                                                                                                      | all addresses            |
| `MAX_MEMORY_USAGE`          | number (`0` to `1`)           | RAM share at which `/api/lean/start` refuses to start new Lean instances .                                                                                                                                                     | `0.9`                    |
| `PRIORITY_MAX_MEMORY_USAGE` | number                        | higher RAM cap for trusted networks marked by nginx, see [nginx setup](../../deploy/nginx/leangame.conf)                                                                                                                       | `0.97`                   |
| `GAMES_DIR`                 | string                        | the path to the folder containing the games, relative from the `server/` folder.                                                                                                                                               | `games`                  |
| `LEAN_MAX_OPEN_DOCS`        | number                        | how many level documents an instance keeps open between checks. Each open document is a separate Lean worker process with the game's imports loaded; the least recently checked document is closed when the limit is exceeded. | `2`                      |
| `LEAN_CHECK_TIMEOUT_MS`     | number                        | maximal duration of a proof check in milliseconds. A check taking longer is answered with `504` and its Lean worker is stopped.                                                                                                | `120000`                 |
| `LEAN_IDLE_MINUTES`         | number                        | an instance without a check or keepalive for this many minutes is stopped                                                                                                                                                      | `5`                      |
| `GITHUB_API_URL`            | string                        | GitHub API base URL                                                                                                                                                                                                            | `https://api.github.com` |
| `IMPORT_MAX_DOWNLOAD_MB`    | number                        | maximal size of a downloaded artifact                                                                                                                                                                                          | `8192`                   |
| `IMPORT_MAX_UNPACKED_MB`    | number                        | maximal unpacked size of an artifact                                                                                                                                                                                           | `40960`                  |
| `DATABASE_PATH`             | string                        | path of the SQLite database, relative from the `server/` folder                                                                                                                                                                | `data/leangame.db`       |
| `CONFIG_PATH`               | string                        | path of the config file, relative from the `server/` folder                                                                                                                                                                    | `config.json`            |
| `STATS_IDLE_MINUTES`        | number                        | a gap between two checks longer than this counts as a break in the play statistics, see [statistics](stats.md)                                                                                                                 | `20`                     |

## Configuration

The config file `server/config.json` (see `CONFIG_PATH`) contains instance specific configuration. Changes apply without a restart.

Some of the config is served to the client over the API (`/api/config`): `announcements`, `contact`, `impressum`, `privacy`, and `estimatedCapacity`, as well as the landing page's memory thresholds derived from `memoryBuffer` and `memoryCooldown`.
Fields marked as _localised_ are either one string for all
languages or an object like `{ "en": "Germany", "de": "Deutschland" }`, where missing languages fall back to `en`.

| Field               | Type                                                                 | Description                                                                                                                                          | Default |
| ------------------- | -------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------- | ------- |
| `featuredGames`     | `({ owner: string, repo: string } \| { url: string, tile: tile })[]` | games listed first by `/api/games`, in this order: imported games, or external games (see below). Featured games which are not imported are skipped. | `[]`    |
| `listImportedGames` | boolean                                                              | whether `/api/games` also lists all other imported games.                                                                                            | `false` |
| `announcements`     | `{ title: localised, message: localised }[]`                         | shown at the top of the landing page, `message` in Markdown                                                                                          | `[]`    |
| `contact`           | object                                                               | contact information shown in the impressum and the privacy policy, see below                                                                         | –       |
| `impressum`         | object                                                               | further content of the impressum, see below                                                                                                          | –       |
| `privacy`           | object                                                               | further content of the privacy policy, see below                                                                                                     | –       |
| `estimatedCapacity` | number                                                               | estimated maximal number of players                                                                                                                  | –       |
| `memoryBuffer`      | number                                                               | the landing page disables game links at `MAX_MEMORY_USAGE - memoryBuffer`                                                                            | `0.1`   |
| `memoryCooldown`    | number                                                               | the landing page re-enables game links once RAM drops a further `memoryCooldown` below that                                                          | `0.02`  |

Subfields:

- an entry of `featuredGames` may also be an external game, `{ "url": string, "tile": tile }`, hosted on another site; its tile links to `url` (http or https) in a new tab, is marked as external and names the host of `url`.
  `tile` has the fields of the `tile` in a game's `game.json`, with `title`, `short`, `long` and `prerequisites` (optional) _localised_.
  `worlds` and `levels` are optional, as these numbers change on the other site; left out, the tile has no such row.
  `image` (optional) is an absolute URL, or a path on this site like `/external/cover.png` for a file in `client/public/` (then the landing page loads nothing from the other site).
  External games with another kind of `url` or `image`, or with other fields missing, are skipped:

  ```json
  {
    "url": "https://example.org/game/",
    "tile": {
      "title": "Example Game",
      "short": { "en": "A short description", "de": "Eine kurze Beschreibung" },
      "long": "A longer description, in Markdown.",
      "worlds": 6,
      "levels": 85,
      "languages": ["en", "de"],
      "image": "https://example.org/game/cover.png"
    }
  }
  ```

| Field                    | Type                                | Description                                                          |
| ------------------------ | ----------------------------------- | -------------------------------------------------------------------- |
| `contact.name`           | string                              | the responsible persons                                              |
| `contact.address`        | localised[]                         | address, one entry per line                                          |
| `contact.phone`          | string                              | phone number                                                         |
| `contact.url`            | string                              | link to further contact details                                      |
| `contact.technicalEmail` | string                              | email address for technical questions                                |
| `impressum.legalForm`    | localised                           | legal form, representation and supervisory authority of the operator |
| `impressum.vatId`        | string                              | VAT identification number (according to §27a UStG)                   |
| `impressum.link`         | `{ label: localised, url: string }` | link to the impressum of the operating institution                   |
| `privacy.serverLocation` | localised                           | country where the server is located                                  |
