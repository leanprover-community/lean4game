# Publishing games

You can publish your game on the official [Lean Game Server](https://adam.math.hhu.de) in a few simple
steps.

## 1. Upload Game to github

First, you need your game in a public Github repository and make sure the github action has run.
You can check this by spotting the green checkmark on the start page, or by looking at the "Actions"
tab.

## 2. Import the game

Open the URL listed under "What's Next?" in the latest action run:

> adam.math.hhu.de/import

There you enter your github username and the repo name and click the button to start the import.

It should eventually report "Done."

## 3. Play the game

Now you can immediately play the game at `adam.math.hhu.de/g/{USER}/{REPOSITORY}`!

## 4. Update

To upload a new version of the game you will have to repeat 1. and 2. whenever you want to publish the updated version.

## 5. Main page

Adding games to the main page happens manually by the server maintainers. Tell us if you want us
to add a tile for your game!

For example, you can [contact Jon on Zulip](https://leanprover.zulipchat.com/#narrow/dm/385895-Jon-Eugster).

### Games hosted on another site

A game which does not run on this server can get a tile on the main page too. The tile links to the
game's site and is marked as external. For such a tile, the maintainers need:

- the URL of the game,
- a title, a short and a longer description, and the languages of the game. The texts may come
  in several languages.
- optionally a picture. It is added to this repository under `client/public/external/`, with its
  author and licence in `client/public/LICENSE_IMAGES.md`, so that the main page loads nothing
  from the other site.

The best way to hand these in is a pull request with the entry for `featuredGames` in
`server/config.json` and the picture. The format of the entry is described in the
[configuration of the server](../server/server.md#configuration). The maintainers then add the
entry to the server.
