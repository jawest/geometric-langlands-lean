# From the checked outline to the geometric proof

The ordinary categorical outline now covers two separate ends of the
argument. In [Part I](https://arxiv.org/html/2405.03599v3#S1.SS6), the
vacuum orbit gives a conditional coarse adjoint; a bounded comparison
gives the lift on compact objects; and a restriction universal property
gives the global comparison. In [Part V](https://arxiv.org/html/2409.09856#S1.SS2),
the supported and open tests detect invertibility together, the tensor
description transports an invertible algebra unit, and conservativity
then gives the equivalence. The [dependency map](DEPENDENCIES.md) links
the individual checked statements. This is not a formalization of the
DG or geometric hypotheses of either part.

## Where to spend the next effort

1. **Make an enriched example work over a field.**
   [GLCMappingComplex.lean](GLCMappingComplex.lean) now constructs the
   scalar-linear mapping complex of two actual cochain complexes, using
   the pinned Mathlib differential, and checks the scalar-forgetting
   comparison. The contravariant/covariant bifunctor is checked, including
   chain-level pre- and post-composition. [GLCMappingSingle.lean](GLCMappingSingle.lean)
   constructs a degree −1 cycle that is not a boundary between two
   one-term complexes on a nonzero object, while degree-zero cochains
   vanish. It also specializes the cycle test to the ground field.
   [GLCMappingUnit.lean](GLCMappingUnit.lean) checks the natural chain
   isomorphism `HomComplex(R[0], G) ≅ G` by evaluation at one, for any
   commutative ring `R`. In degree `n`, the inverse sends an element
   of `Gⁿ` to the cochain that takes the free generator to that element.
   All other source components vanish and the source differential is zero.
2. **Test a derived mapping complex and extension.** The underived
   mapping complex does not descend through quasi-isomorphisms in both
   variables without appropriate models or resolutions. Establish the
   comparison for suitable sources rather than all source complexes.
   [GLCMappingUnitDerived.lean](GLCMappingUnitDerived.lean) proves
   preservation and reflection of target quasi-isomorphisms for
   `R[0]` and identifies the localized functor with the identity on
   Mathlib's ordinary derived category. It checks that the resulting
   natural isomorphism restricts to evaluation on presented complexes.
   [GLCMappingUnitHomology.lean](GLCMappingUnitHomology.lean) computes
   cohomology naturally in the target, compares with the cohomology
   functor on the ordinary localization, and realizes the field
   example's nonzero class in degree −1. This does not identify these
   groups with shifted morphisms or supply an enriched localization.
   [GLCFreeSourceHomotopy.lean](GLCFreeSourceHomotopy.lean) identifies
   maps from `R[0]` modulo chain homotopy with degree-zero cohomology:
   evaluation gives a cycle and homotopy gives exactly a boundary.
   The comparison is scalar-linear.
   [GLCFreeSourceDerivedHom.lean](GLCFreeSourceDerivedHom.lean) computes
   degree-zero ordinary derived morphisms out of `R[0]` by the same
   evaluation, naturally under postcomposition by derived morphisms of
   presented targets. Target fractions reduce the calculation to
   the homotopy comparison.
   [GLCFreeSourceShiftedHom.lean](GLCFreeSourceShiftedHom.lean) checks
   the comparison for every integer shift, including naturality for
   target chain maps, and transports the original negative-degree
   witness to a nonzero shifted derived morphism.
   [GLCFreeSourceGenerator.lean](GLCFreeSourceGenerator.lean) proves
   that shifted maps from the free source detect isomorphisms and
   zero objects of the ordinary derived category.
   [GLCExactColimitHomology.lean](GLCExactColimitHomology.lean) constructs
   the chain-level cohomology comparison with exact colimits, checks
   naturality and the colimit legs, and shows that exact colimits
   preserve objectwise quasi-isomorphisms. The module cases use AB4 for
   coproducts and AB5 for filtered colimits.
   [GLCDerivedCoproduct.lean](GLCDerivedCoproduct.lean) constructs
   coproducts in the ordinary derived category from exact coproducts
   in the coefficient category. Right fractions assemble the map out
   of the coproduct; for uniqueness, left fractions and componentwise
   null homotopies reduce to the chain-level universal property.
   [GLCFreeSourceCompact.lean](GLCFreeSourceCompact.lean) then proves
   cohomology preserves these coproducts, identifies the additive
   representable with underlying degree-zero cohomology, and verifies
   the usual coproduct criterion for compactness. Together with
   shifted detection this gives an ordinary triangulated compact
   generator.
   [GLCFieldCohomologyModel.lean](GLCFieldCohomologyModel.lean) constructs
   a homotopy equivalence from the zero-differential cohomology model of
   an arbitrary complex of vector spaces. It includes a direct chain
   retraction and proves that every acyclic complex over a field is
   contractible. The splitting choices are objectwise, not a natural
   chain-level comparison.
   [GLCFieldPerfect.lean](GLCFieldPerfect.lean) characterizes the perfect
   objects of the ordinary derived category over a field by bounded
   finite-dimensional cohomology. It constructs zero-differential finite
   free representatives with bounded rank support and recovers the rank
   profile uniquely from cohomology. A one-term rank-one example passes,
   while rank one in every degree fails perfectness.
   [GLCFieldBasisCoproduct.lean](GLCFieldBasisCoproduct.lean) shows that
   a graded basis gives a coproduct cocone of one-term fields with the
   universal property against arbitrary target complexes. Ordinary
   localization preserves the cocone. Thus every derived object over a
   field admits such a decomposition, and a perfect object admits one
   with finitely many summands.
   [GLCCoproductCompactness.lean](GLCCoproductCompactness.lean) proves
   the general finite-support criterion for additive coyoneda to preserve
   coproducts. It checks closure under retracts and finite coproducts, and
   shows that a compact source mapping into any coproduct factors through
   a finite subcoproduct.
   [GLCFieldCompactPerfect.lean](GLCFieldCompactPerfect.lean) proves that
   perfect objects of the ordinary derived category over a field are
   exactly the compact objects for small coproducts. The forward direction
   uses compact one-term fields and finite sums. For the converse, finite
   support of the identity makes the object a retract of a finite sum of
   one-term fields; bounded finite-dimensional cohomology passes to that
   retract. This completes the ordinary compactness test.
   [GLCDgComplexes.lean](GLCDgComplexes.lean) packages the actual linear
   mapping complexes into a dg model, with bilinear composition, units,
   associativity and the signed Leibniz rule. The full restriction to
   split field complexes includes by identity on every Hom complex.
   Every field complex is chain-homotopy equivalent to an object of that
   restriction. Its Hom differentials are zero, not its nonzero-degree
   Hom groups.
   [The strict cone test](GLCDgStrictCone.lean) realizes the two inclusions
   and the graded right projection in Mathlib's mapping cone. Projecting
   the differential of the left inclusion recovers the original map.
   In the split model this differential vanishes, so even a nonzero
   identity cannot have these strict data. This leaves cones up to
   homotopy open.
   [GLCDgHZero.lean](GLCDgHZero.lean) forms H⁰ by quotienting closed
   degree-zero arrows by boundaries, checks the two-sided congruence
   using signed Leibniz, and proves compatibility with chain-homotopy
   classes and their composition. The split field inclusion is a dg
   quasi-equivalence: its Hom maps are isomorphisms of complexes and its
   H⁰ functor is essentially surjective.
   [GLCFieldDgLocalization.lean](GLCFieldDgLocalization.lean) proves that
   a quasi-isomorphism between split field complexes is a chain
   isomorphism, then uses the homotopy splittings to show that an arbitrary
   field quasi-isomorphism is a chain homotopy equivalence with the
   original forward map. H⁰ of the ambient and split field dg models
   therefore presents the ordinary derived category, compatibly with
   localization of chain maps.
   [GLCDgMappingInvariance.lean](GLCDgMappingInvariance.lean) transports
   chain homotopies to the full Hom complexes by right composition or
   by signed left composition. Both variables preserve actual homotopy
   equivalences, hence field quasi-isomorphisms, simultaneously as well
   as separately. The audit tests the induced isomorphism in degree −1.
   [GLCDgMappingShift.lean](GLCDgMappingShift.lean) constructs chain
   isomorphisms for shifting either variable, with the same shift in the
   target and the opposite shift in the source, and verifies naturality in the unshifted
   variable. The audit checks an odd source shift on the identity cochain
   over the rationals, where the sign is observable.
   [GLCDgShiftFunctor.lean](GLCDgShiftFunctor.lean) checks that simultaneous
   shifting by `a` acts on degree `n` cochains with sign `(-1)^(a*n)`.
   The signed shift is a strict dg functor, agrees with the ordinary shift
   on chain maps, and is a chain isomorphism on each Hom complex.
   The inverse shift on objects gives essential surjectivity on H⁰,
   so each signed shift is a dg quasi-equivalence.
   [GLCDgShiftComposition.lean](GLCDgShiftComposition.lean) checks that
   the shift-by-sum isomorphism and its inverse commute with every graded
   cochain. It checks the zero comparison and both unit and triple-shift
   associativity equations on the degree-zero comparison cochains.
   The rational smoke test verifies that the signs from two odd shifts
   cancel.
   [GLCDgMappingBiprod.lean](GLCDgMappingBiprod.lean) verifies both
   binary direct sum comparisons as isomorphisms of full Hom complexes.
   The forward and inverse maps use actual biproduct projections and
   inclusions, in variance-appropriate order. Both comparisons are
   natural in the other variable. The audit checks that cross terms
   vanish in degree −1. Next construct finite-family direct sums and
   verify the empty-family case.
   These are dg foundations, not a dg localization, nerve, or stable
   Ind-completion.
3. **Pick the smallest geometric end-to-end test.** Use the torus
   identification of lifted and coarse targets in
   [GLC I §1.5.4](https://arxiv.org/html/2405.03599v3#S1.SS5), with the
   Fourier–Mukai normalization of §1.5.3 as a check. Start by specifying
   which derived moduli objects and kernel need to exist, not by declaring
   the torus equivalence as a field of a structure. The torus removes the
   nilpotent-lift distinction; it does not supply Ran/Hecke or the
   general singular-support argument.

## Split torus calculation and its boundary

[GLC1Torus.lean](GLC1Torus.lean) treats the local algebra behind
[GLC I §§1.5.3–1.5.4](https://arxiv.org/html/2405.03599v3#S1.SS5).
In split coordinates the dual torus has points `ι → Rˣ` for a finite index
type `ι`. The kernel of reduction from dual numbers consists of
`1 + εv`. Conjugation fixes every such point. Thus every polynomial on the
dual Lie algebra is coadjoint-invariant, including each coordinate. By
[Arinkin–Gaitsgory §§11.1.1–11.1.2](https://arxiv.org/pdf/1201.6343v4#page=103),
the local test for nilpotence is equality with the origin on all invariant
polynomials. `chevalley_eq_zero_iff` proves this forces the covector to
vanish and proves the converse over every commutative test algebra.
The audit checks a nonzero square-zero coefficient over the dual numbers.

The following geometric steps remain open.

* Construct derived de Rham local systems for the dual torus on the curve.
  Identify their singularity stack with triples consisting of a bundle,
  connection and horizontal coadjoint section
  ([Corollary 10.4.7](https://arxiv.org/pdf/1201.6343v4#page=97)).
  Apply the local criterion in trivializations and descend vanishing.
* Construct singular support and identify the zero-support subcategory of
  IndCoh with the image of QCoh
  ([Corollary 8.2.8](https://arxiv.org/pdf/1201.6343v4#page=78)).
  This supplies the target identification in §1.5.4.
* For §1.5.3 one also needs the two bundle stacks, the Weil-pairing
  Poincaré line bundle, and the enhanced Fourier–Mukai transform from
  D-modules on `Bun_T` to QCoh on dual local systems. The coarse functor
  first applies inversion, then the enhanced transform. Only the effect
  of inversion on tangent coordinates is checked here.

## Reuse decision

The current Mathlib pin has
[graded cochains, their differential and signed composition](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Homology/HomotopyCategory/HomComplex.lean),
[ordinary derived categories](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Homology/DerivedCategory),
and [ordinary Ind-objects](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Limits/Indization).
Use the first of these now. The other two are useful checks on an
enhancement, not substitutes for one.

Two candidates for a separate compatibility trial are
[DerivedAlgGeo's DG category implementation](https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/dd60ee77ff48a88bf1c6d94e7911e993f634a36e/DerivedAlgGeo/Algebra/Homology/DGCategory/Basic.lean)
and [the ∞-Cosmos project](https://github.com/emilyriehl/infinity-cosmos/tree/d5b7e3ca91c8fe51cacbdf580d7e39ead4945ec6).
The former explicitly distinguishes its
[H⁰ presentation](https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/dd60ee77ff48a88bf1c6d94e7911e993f634a36e/DerivedAlgGeo/CategoryTheory/Triangulated/DGEnhancement/Basic.lean)
from reconstructing DG data from H⁰. Both use newer toolchains. Do not
upgrade the project or add either dependency on the strength of its
README. Require a pinned build and axiom audit of the actual
declarations that would replace or extend the field example.

For proof compression, keep two ledgers: which formal glue is removed
and which mathematical input is removed. For example, the compact-stage
comparison isolates the eventual coconnectivity estimate rather than
proving it. At the other end, the triangle shortcut avoids using the
category of modules at the final implication, but not the geometric
proof of the tensor description or of invertibility of the algebra unit.
