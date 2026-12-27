# PluPlu on First Pair

slug: pluplu
shelf: programming, querygraph
default_edition: full

## Ownership

The [guide branch](https://github.com/firstpair/pluplu/tree/guide) in firstpair/pluplu owns the text, examples, typesetting, captures, measurements and original swan artwork in `guide/`. It preserves the checker submitted in [PR 615](https://github.com/leanprover/lean-kernel-arena/pull/615) at `79758f94e65c5fb9f34d06fe1a802c07ffd9bb43`. The book has its own version in `book.build.json`. The source commit on the imprint identifies the book edition. First Pair owns the publishing scripts, public catalog, hosted editions and route maps. Read `~/src/firstpair/AGENTS.md` before publishing.

## Build

From the root of a full clone on the guide branch, use the pinned FTLC fetched by Make, Python 3 and Lean through Elan.

```sh
make
elan toolchain install leanprover/lean4:v4.38.0-rc1
python3 guide/check.py
python3 guide/evidence/history.py
"$HOME/src/firstpair/publishing/scripts/build-library-book.sh" --repo-root "$PWD"
```

The builder joins the eleven Markdown chapters in lexical order. Build from a clean pushed commit. Keep the versioned files in `guide/dist` and intermediates in `guide/build` out of Git. If you change the diagrams, run `typst compile --ppi 240 guide/art/diagrams.typ "guide/build/plate-{n}.png"` and use plates 1, 2 and 3 as `tickets.png`, `row.png` and `clocks.png` in `guide/art`. The cover and headboard must match the corresponding PNGs in `~/iCloud/Art`.

## Publish

From a clean, pushed First Pair main checkout with the publishing dependencies installed, set `book` to the absolute path of the owning clone. The following commands use the single complete edition. Pushing the First Pair catalog commit deploys it through the Git integration.

```sh
book="$HOME/src/pluplu-book"
publish_pluplu_guide() {
  npm run library:publish -- "$book" \
    --slug pluplu --title "PluPlu" --kicker "A fast C++ port of Lean" \
    --accent "#99351e" --lang en \
    --description "$(sed -n 's/^description: //p' "$book/guide/metadata.yaml")" \
    --source "https://github.com/firstpair/pluplu/tree/guide" \
    --tags "PluPlu,Lean,C++,FTLC,Proof checker,Mathlib,Continuous proving" "$@"
}
publish_pluplu_guide --dry-run --no-build --no-smoke --no-deploy --no-icloud
publish_pluplu_guide --no-deploy
```

Verify the live [book](https://firstpair.org/books/pluplu/), [reader](https://firstpair.org/read/pluplu/), [chapters](https://firstpair.org/read/pluplu/chapters/), [PDF](https://firstpair.org/pluplu/pdf/) and [EPUB](https://firstpair.org/pluplu/epub/). Compare the downloads and the stamped regular files in iCloud Books with the build. Ensure First Pair's manifests are committed and pushed.
