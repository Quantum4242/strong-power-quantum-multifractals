#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# The shipped TeX is canonical. To regenerate from the Markdown:
# python3 typeset.py  # requires Pandoc 3.x
# Required system fonts: Noto Serif, Noto Sans, Noto Serif CJK SC, Noto Sans CJK SC.
if [[ "${1:-}" == "xelatex" ]]; then
  for f in paper-en.tex paper-zh.tex; do
    xelatex -interaction=nonstopmode -halt-on-error "$f"
    xelatex -interaction=nonstopmode -halt-on-error "$f"
  done
else
  # For an offline Tectonic cache on a TeX Live system, supply missing Type 1 fonts.
  # Normal online Tectonic builds can obtain the fonts through the TeX bundle.
  if [[ "${1:-}" == "-C" && -d /usr/share/texlive/texmf-dist/fonts/type1/public ]]; then
    for src in /usr/share/texlive/texmf-dist/fonts/type1/public/{amsfonts/symbols,amsfonts/cm,cm}/*.pfb; do
      [[ -f "$src" ]] || continue
      [[ -f "${src##*/}" ]] || cp "$src" .
    done
  fi
  for f in paper-en.tex paper-zh.tex; do
    tectonic "$@" --keep-logs "$f"
  done
fi
