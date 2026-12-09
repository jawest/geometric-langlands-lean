# Geometric Langlands in Lean

Early work toward formalizing the characteristic-zero, global, unramified
construction in [Gaitsgory–Raskin, GLC I](https://arxiv.org/abs/2405.03599).
This is **not** a Lean proof of geometric Langlands.

## First milestone: the coarse adjoint and its vacuum normalization

[GLC1Coarse.lean](GLC1Coarse.lean) formalizes the ordinary Hom-set calculation
behind GLC I §§1.3.8 and 1.4.1–1.4.6. Given the orbit functor
F : S → A and objectwise representations of Hom_A(F(-), M), natural in the
spectral variable, it uses Mathlib to construct the right adjoint R and its
adjunction. Given an isomorphism from F(1) to the Whittaker vacuum W, it
constructs the natural isomorphism Hom_S(1, R(-)) ≅ Hom_A(W, -).
The bundled Type-valued statement uses equal Hom universes on the two sides.

The categories, actual orbit functor, representing objects, and vacuum are
inputs, not geometric constructions checked here. The statement does not yet
encode mapping complexes, higher coherence, continuity, QCoh-linearity, or
nilpotent singular support. The earlier dependency-free calculation is retained
as an [example](examples/Standalone.lean), not as a required library.

## Build

With Elan installed, run:

```sh
lake exe cache get Mathlib.CategoryTheory.Adjunction.Basic # optional
sh check.sh
```

See [verification notes](CHECKS.md) for what the checks establish and
[reuse decisions](REUSE.md) for source provenance.

## Next milestones

1. Construct the orbit functor from a categorical action and identify its
   value at the unit. Keep this separate from constructing the spectral action.
2. Set up the enriched adjunction and its geometric inputs: half-twisted
   D-modules, derived LocSys, and the vacuum Poincaré object.
3. Track GLC I Theorem 1.6.2, the eventual coconnectivity estimate on compact
   objects, separately from the IndCoh lift in Corollary 1.6.5.
