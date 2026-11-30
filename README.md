# Erdős problem 142, lower variant (Palomar snapshot)

**Status:** public snapshot prepared for Palomar. Not yet submitted or
registered on Palomar.

**Author and responsible maintainer:** Thiago Campos  
**ORCID:** https://orcid.org/0009-0002-7393-953X

This snapshot packages a Lean 4 formalization of the *lower variant* of
Erdős problem 142, as stated in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`Erdos142.erdos_142.variants.lower`):

> For every integer \(k > 1\), \(r_k(N) = o_k(N / \log N)\),
> where \(r_k(N)\) is the largest size of a subset of \(\{1,\ldots,N\}\)
> with no non-trivial \(k\)-term arithmetic progression.

It is **not** a formalization of an asymptotic formula for \(r_k(N)\),
and it should not be described as having “solved” problem 142.

## Credits

- **Thiago Campos** (ORCID [0009-0002-7393-953X](https://orcid.org/0009-0002-7393-953X)):
  author and responsible maintainer of this formalization and of the
  bridge connecting the catalogue statement to OpenAI’s density bound.
- **OpenAI**, [openai/math](https://github.com/openai/math) @ `3344da5`,
  *Quasipolynomial Bounds for Arithmetic Progressions*, Apache-2.0:
  the mathematics and Lean proof of
  `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`. The mathematics and
  the statement of that theorem are unchanged. For Lean 4.35 the files
  received mechanical `module` headers and API-compatibility edits
  (mostly in proofs), all listed in the dependency's `PORT_CHANGES.md`.
- **The Formal Conjectures Authors**,
  [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  @ `9097e2f`, Apache-2.0: the statement of record and the
  `IsAPOfLength*` definitions vendored into `Challenge.lean`.

AI tools assisted with packaging and the Lean 4.35 port. They are not
authors or maintainers.

## Why this snapshot exists

AI-generated solutions are appearing fast and are scattered across many
places; we are porting them and organizing them in a reputable registry.
We are not claiming credit for the result, and full credit goes to the
original authors (the proof is from openai/math; Thiago Campos ported it to
Lean 4.35 and Mathlib).

## Layout

Palomar-style files (this directory):

- `Challenge.lean` — Mathlib-only statement (deliberate `sorry`)
- `Solution.lean` — the same statement, proved
- `comparator.json` — Comparator configuration (standard axioms only)
- `formalization.yaml` — v0.4 metadata, including ORCID
- `LICENSE` — Apache-2.0
- `NOTICE` — third-party attribution
- `Bridge/` — the human-written bridge, including `NodeH1.lean` (not a
  Palomar compared declaration)

The OpenAI Progressions tree is a separate Lake **git** dependency
(`openai_math`, a slim Mathlib-only package; see `lakefile.toml`), public at
[mucoucah/oaimath-progressions-slim](https://github.com/mucoucah/oaimath-progressions-slim)
and pinned to commit `5383909b55549024c663467269cafb7e1514bc20`.
It is kept separate rather than vendored so that OpenAI's work stays clearly
attributed and isolated from our bridge. Its files already carry `module`
headers and are all well under 10,000 lines.

## Toolchain

- Lean: `leanprover/lean4:v4.35.0` (at or above Palomar’s floor
  `v4.35.0-rc2`, and matched to Mathlib’s `v4.35.0` toolchain)
- Mathlib: tag `v4.35.0`

A complete kernel check already exists on Lean 4.34.1 / Mathlib
`d13f23b`. This snapshot is the 4.35 port of that work.

## Repositories

- This snapshot: [mucoucah/erdos142-lower-palomar](https://github.com/mucoucah/erdos142-lower-palomar)
- Dependency: [mucoucah/oaimath-progressions-slim](https://github.com/mucoucah/oaimath-progressions-slim)

This is a dedicated repository, separate from the `open-math-agents`
contest fork (which is pinned for the 4.33.1 contest checker and contains
many unrelated files).

## Local checks

From this directory, after `lake update` and `lake exe cache get`:

```bash
lake build Challenge
lake build Solution
lake build Bridge
lake comparator comparator.json
```

Do not run Palomar sign-in, `Register`, or any `git push`.
