# MagmaProjective

Non-associative shifted magmas, projective order classification, and exact quantum gate synthesis via twisted Clifford algebras in Lean 4 (Pure Init, Zero-Mathlib).

Continuation of `ShiftedMagmas` (DOI: 10.5281/zenodo.25080194) and `CliffordOdd` / `boundary-inversion-lean4`: frozen verified modules included.

## Verification

Pure Lean 4 (Init only, no Mathlib). CI: every module compiled by Lean, zero `sorry`, axioms checked via `#print axioms` (propext, Classical.choice, Quot.sound only).

## Structure

- Frozen verified modules (from `boundary-inversion-lean4`): untouched, source of truth remains the parent repository.
- New program modules: added one at a time, each green before the next.
