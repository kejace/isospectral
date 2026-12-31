# Isospectral hyperbolic surfaces (`kejace/isospectral`)

Lean 4 (`v4.37.0-rc1`, module system) formalizations and companion manuscripts on closed hyperbolic surfaces with the same
Laplace spectrum, built on TauCeti and on the shared core library
[`kejace/isospectral-core`](https://github.com/kejace/isospectral-core). Each paper has its own subdirectory with its own
`lean-toolchain`, `lake-manifest.json`, `Challenge.lean` and `Solution.lean`.

## Projects

| Subdirectory | Scope | Status |
|---|---|---|
| [`isospectral-g3/`](isospectral-g3/) | Two closed orientable hyperbolic surfaces of genus 3 which are isospectral and not isometric | Proved in Lean; paper in `isospectral-g3/paper/` |

## Architecture

- **Shared core ([`kejace/isospectral-core`](https://github.com/kejace/isospectral-core)):** pinned per project to an exact
  commit in `lake-manifest.json` and imported only by `Solution.lean` and the proof modules.
- **Standalone statements:** `Challenge.lean` imports only Mathlib and TauCeti, so the statement can be read without the core.
- **License:** Apache-2.0 (see [`LICENSE`](LICENSE)).
