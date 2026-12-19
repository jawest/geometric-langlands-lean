# Reuse decisions

- **Direct dependency:** Mathlib's
  [Adjunction API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Adjunction/Basic.html#CategoryTheory.Adjunction.rightAdjointOfEquiv)
  supplies the functor and adjunction from objectwise Hom equivalences natural
  in the spectral variable. The GLC-specific normalization stays here.
- **Reference only:** The [public GRH rewrite](https://github.com/lsernau/grh-lean)
  is useful for future arithmetic examples. Its arithmetic representation
  and cohomology structures do not give the categorical spectral stack or
  Ran-space Hecke action. No GRH code imported or copied.
- **Reference only:** [Manjul Bhargava's cyclic-reduction project](https://hexagonmath.org/2610.00699v1)
  formalizes deductions from analytic and arithmetic inputs not used here.
- **Scheme-level lead:** The anonymous
  [resolution sources posted by Bhargav Bhatt and János Kollár](https://www.math.ias.edu/~bhatt/resolutions/index.html)
  have a [flat-surjective ideal-sheaf pullback lemma](https://github.com/CBirkbeck/resolutionOfSingularities/blob/31c5631b817735908d72adef5215744094d0782a/ResolutionCharZero/Descent/FlatDescentIdealSheaf.lean).
  That is not categorical descent of D-modules. No code copied or vendored;
  redistribution terms were not verified.

## Foundation reconciliation (2026-12-12)

The dependency remains Lean v4.19.0 with Mathlib at
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Links to external
implementations below are revision-pinned. Source inspection is not a
build or axiom audit, and kernel checking does not imply a statement
matches the geometry we need.

### Reuse on the current pin

| Layer | Use upstream | What stays here |
| --- | --- | --- |
| Chain-level algebra | [Mathlib HomComplex](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Homology/HomotopyCategory/HomComplex.lean), mapping cones and ordinary derived localization. | Scalar-linear packaging of the actual families of Hom complexes and comparison on maps, not a second definition of the differential. |
| First simplicial layer | [Good truncation](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Homology/Embedding/TruncLE.lean) followed by [abelian Dold–Kan](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicTopology/DoldKan/Equivalence.lean). | [Linear Hom mapping modules and their normalization](GLCMappingSimplicial.lean), with [bounded field and truncation tests](GLCMappingSimplicialTests.lean), [Moore boundary criteria in terms of edges and triangles](GLCMappingMoore.lean) and [the natural identification of normalized H₀ with chain maps modulo homotopy](GLCMappingHZero.lean). [Bilinear composition on normalized H₀](GLCMappingHZeroCategory.lean) makes this comparison an equivalence of ordinary categories. [The natural shifted comparison](GLCMappingHOne.lean) identifies normalized Hₙ with chain maps into the target shifted by −n modulo homotopy. [Bilinear H⁰ actions](GLCMappingActions.lean) descend the simplicial action on each Hₙ to homotopy classes. [Graded composition on homology](GLCMappingProduct.lean) uses [shifted morphism composition](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Shift/ShiftedHom.lean) to obtain an associative, unital bilinear product extending both actions. [The graded category interface](GLCMappingGraded.lean) records the homogeneous degree, characterizes the image of the degree-zero inclusion and recovers the original linear H₀ category. [Oplax monoidal normalization](GLCAlexanderWhitneyOplax.lean) uses the [Alexander–Whitney chain map](GLCAlexanderWhitneyTotal.lean), [associativity](GLCAlexanderWhitneyAssociativity.lean) and [unit laws](GLCAlexanderWhitneyUnit.lean) with Mathlib’s `Functor.OplaxMonoidal`. [The lax tensorator on inverse Dold–Kan](GLCAlexanderWhitneyGamma.lean) uses [Mathlib’s right adjoint construction](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Monoidal/Functor.lean) and specializes to the truncated mapping complexes. [Simplicial composition](GLCMappingSimplicialComp.lean) follows that tensorator by Γ of the [chain product](GLCMappingChainsComp.lean). The normalized cut formula recovers chain-map composition on vertices and proves both simplicial unit laws. [Associativity and enrichment](GLCMappingSimplicialAssoc.lean) transport cochain associativity through the lax tensorator and bundle the mapping modules using [Mathlib’s enriched category interface](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Enriched/Basic.lean). [Change of base](GLCMappingSSet.lean) uses Mathlib’s `TransportEnrichment` with the pure tensor map, [Kan fillers](GLCMappingKan.lean) and [the simplicial nerve](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicTopology/SimplicialNerve.lean). The nerve vertices identify with complexes. [The inner horn proof](GLCNerveAssembly.lean) verifies [Mathlib’s quasicategory condition](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicTopology/Quasicategory/Basic.lean) for the nerve of every locally Kan simplicial category, including this model. [The homotopy category comparison](GLCMappingHo.lean) recovers the chain homotopy category. [Edge equivalences](GLCMappingEdgeEquivalence.lean) use this comparison and [field splittings](GLCFieldDgLocalization.lean) to characterize quasi-isomorphisms by inverse edges with two coherent triangles. The comparison with simplicial-set homotopy groups remains open. |
| Ind and classical geometry | [Ordinary Ind](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/CategoryTheory/Limits/Indization) and [scheme module sheaves](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/AlgebraicGeometry/Modules/Sheaf.lean). | Use ordinary Ind as a comparison, not as stable Ind. The module sheaves are not derived QCoh, IndCoh, or D-modules. |

The [optional compatibility probe](examples/UpstreamFoundations.lean)
imports and checks the exact APIs on the existing pin. Use the cache for
the four imports shown in the file, then run
`lake env lean examples/UpstreamFoundations.lean`.

The composite uses only `propext`, `Classical.choice`, and `Quot.sound`.
The truncation at degree zero uses cycles, not the full degree-zero
term, so degree-zero simplices come from closed cochains.

### Compare or port selectively, not new dependencies

| Candidate | Verified overlap and decision |
| --- | --- |
| [DerivedAlgGeo DGCategory](https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/dd60ee77ff48a88bf1c6d94e7911e993f634a36e/DerivedAlgGeo/Algebra/Homology/DGCategory.lean), Lean 4.35 | Selected DG and strict-cone modules built separately on their own pin. Its linear DG structures, shifts, adjunctions, and H⁰ comparison overlap with our work. Prefer a comparison on the same Mathlib complexes, preserving the Hom differential, composition, identity and shift signs, over expanding two generic DG APIs. No dg nerve or stable Ind construction identified in the inspected revision. |
| [∞-Cosmos](https://github.com/emilyriehl/infinity-cosmos/tree/d5b7e3ca91c8fe51cacbdf580d7e39ead4945ec6), Lean 4.34.0-rc1 | Source-checked candidate for quasi-categories and the formal theory of ∞-categories. Not a verified import on our pin, and not a construction of the stable category of field complexes or its stable Ind universal property. |
| [AxiomMath Stacks: site descent](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksCore/CategoryTheory/Sites/Descent/DescentData.lean) and [derived DG-module localization](https://github.com/AxiomMath/Stacks/blob/0fda22615cc667db43a1f335ab21abba659c976e/StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DifferentialGradedDerivedCategoryLocalization.lean), Lean 4.37.0-rc1 | Read Core descent first. Frontier has ordinary derived localization for DG-module sheaves on a ringed site, including an acyclic-cone comparison. A DG module over a DG algebra on a site is not a sheaf of algebraic differential-operator modules on `Bun_G` with shriek descent. Review the exact Frontier hypotheses and dependencies before using it. |
| [Alper's Stacks and Moduli: fpqc principal bundle descent](https://github.com/JarodAlper/stacks-and-moduli/blob/b3699d1342bfd3344b69d5299bf4b905c1e40afb/StacksAndModuli/API/GlobalPrincipalBundleFpqcDescent.lean), Lean 4.34.0-rc1 | Its `exists_gluing_of_underlying` constructs the comparison maps assuming underlying gluing data, properties of the glued projection, and invertibility of the descended torsor map. It is not itself effectivity for arbitrary fpqc torsor descent data. First classical lead for a `Bun_G` construction, not `Bun_G` on a varying curve family or derived `LocSys`. Check the surrounding hypotheses and the upstream project's explicit misformalization warning before porting. |
| [Weil conjectures: affine perfect graded-Hom descent](https://github.com/formal-arithmetic-geometry/weil-conjectures/blob/a2ae5ad0333b1556ca991af66f8ca85ac4ed983f/WeilConjectures/Algebra/Homology/AffinePerfectGradedHomDescent.lean), Lean 4.36 | Named comparison for perfect complexes over affine rings. A candidate for spectral-side affine algebra, not descent of the full derived category. Its étale/pro-étale formalism is not the de Rham D-module formalism. |
| [AlgebraicAnalysis: differential operators and localization](https://github.com/itpplasma/algebraic-analysis/tree/22b3946c0cfc13960cd238319acea76ae0d5f168/AlgebraicAnalysis/DifferentialOperators), Lean 4.35.0-rc3 | Best affine automorphic-side candidate: intrinsic finite-order operators, the polynomial `weylGenerator_commutator` and `weylEquiv`, smooth algebra results, and separate localization modules. Use the [Global Stafford application](https://github.com/itpplasma/global-stafford-formal/tree/0960073f46443e44d1ad673841abbcf262f48264) as a worked reference, not as a dependency. Operators on affine rings do not by themselves provide derived D-modules, !-pullback, or half-twisted descent on stacks. |
| [LeanCondensed: derived solid scaffold](https://github.com/dagurtomas/LeanCondensed/blob/339ecc99fdc4bdb68ef248c16da0148dce61a639/LeanCondensed/Projects/DerivedSolid.lean), Lean 4.34.0-rc2 | Reference only. This file explicitly leaves derived tensor and adjunction obligations with `sorry`; ordinary derived interfaces here are not a stable category or a completed derived enrichment. |
| [Independent Langlands blueprint](https://github.com/przchojecki/langlands/tree/f1af78f011c7371b08916153eaf60fc2fc5e0379) | Useful cross-check of decomposition only. No Lean files or toolchain at this revision. |

No external code was copied or vendored. Before adding an import or
porting code, verify the license for the specific files, review
statement fidelity, run a pinned build and transitive axiom audit, and
show that the result replaces a concrete local obligation. If an
upgrade wins, test it separately against the entire current audit
before changing the project's pin.

### What to build next

- On the categorical side, compare normalized homology with homotopy
  groups of the underlying simplicial sets, starting with the field test
  where normalized H₀ vanishes and H₁ is the field. Composition requires
  a monoidal comparison. Stable Ind still requires a higher-categorical
  universal property.
- On the geometric side, run an affine operator compatibility spike
  before writing a D-module API from scratch. Take a single
  polynomial ring over a characteristic-zero field, test the actual
  multiplication/derivation commutator and its restriction to a
  principal open, and audit only the required declarations. Treat these
  as tests of the operator algebra, not of categorical descent.
- In parallel, compare the fpqc torsor interfaces from Alper
  and StacksCore against the ordinary functor of points
  `S ↦ G-torsors on X × S`. A reusable proof of effective descent of
  that groupoid would discharge a real input to `Bun_G`; extending to
  local systems needs integrable connections or a de Rham prestack and
  the derived mapping-stack construction.
- No inspected implementation supplied the exact GLC inputs:
  half-twisted D-modules and !-descent on `Bun_G`, derived
  `LocSys` with nilpotent singular support, or the Ran/Hecke spectral
  action. Keep those as explicit gaps, not abstract interfaces counted
  as their proofs.

### Affine operator compatibility result

The [localization construction in AlgebraicAnalysis](https://github.com/itpplasma/algebraic-analysis/blob/22b3946c0cfc13960cd238319acea76ae0d5f168/AlgebraicAnalysis/DifferentialOperators/LocalizedPolynomialDerivations.lean)
uses the same Mathlib Kähler base-change API already present at the 4.19
pin (with the same-universe restriction recorded in our module).
[GLCAffineOperator.lean](GLCAffineOperator.lean) uses that API directly
and proves uniqueness by clearing a unit denominator. It checks the
Weyl commutator before and after restriction to the basic open and the
derivative of its inverse coordinate. No AlgebraicAnalysis dependency
is required for this slice. The full Weyl algebra presentation and
operator-ring comparison are not imported, and the test says nothing
yet about categorical D-module descent.

### Affine Picard compatibility result

OpenAI's `affineTildeIso` uses the newer
`Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree`, which is not a
module at the Lean 4.19 pin. It has not been imported. The smaller
stalk comparison needs no upgrade: [GLCAffineLineStalk.lean](GLCAffineLineStalk.lean)
uses the pin's actual `tildeInModuleCat` and `Tilde.toStalk`. It proves
functoriality of localization on stalk maps and a rank-one frame
comparison compatible with fraction representatives and changes of frame. The smoke
test uses the fraction 3/X at the generic point of the affine line. The comparison is base-ring linear; gluing rank-one frames
or constructing the global Poincaré line bundle remains separate.

### Affine pullback and the fpqc comparison

This compares Chris Dare’s DerivedAlgGeo at
`0f72cbc21799dac75b232d0eaa8e4ca1561ef828` (Lean 4.35) with this
repository's Lean 4.19 definitions. No cross-version import is needed.

* For A → B, the forward map from the pullback of the associated sheaf
  to the sheaf of B ⊗ₐ M has mate m ↦ 1 ⊗ m. Compare
  [pullbackSpecMapTildeIso_unit_apply][dag-unit] with
  [pullToTensor_transpose](GLCAffineTildeBaseChangeMap.lean) and
  [toPush_numerator](GLCAffinePullbackHom.lean).
  [Scheme.tildeStrongTrans][dag-strong] uses the **inverse** of this
  forward map for naturality.
* For A → B → C, [extendScalarsComp'_inv_app_tmul][dag-comp] takes
  t ⊗ (s ⊗ m) to (t · image(s)) ⊗ m. Our
  [cancelTensor_tmul](GLCAffinePullbackTower.lean) writes the coefficient
  as s • t, equal by commutativity. [iterated_pull_transpose](GLCAffinePullbackCoherence.lean)
  computes the mate of the iterated map including this cancellation.
  [tower_path](GLCAffinePullbackTowerPaths.lean) proves equality with
  the direct route after identifying the composite scheme map.
* For a tower R → S → T → U with compatible algebra structures,
  [pull_assoc](GLCAffinePullbackThree.lean) compares two maps from
  the three successive scheme pullbacks to the sheaf of U ⊗ᵣ M.
  Cancelling S first gives ((s • t) • v) ⊗ m on a tensor
  v ⊗ (t ⊗ (s ⊗ m)). Cancelling T first gives (s • (t • v)) ⊗ m.
  Naturality moves the first cancellation through the final pullback.
  Reassociating the three adjunctions gives the same mate. It sends
  each global numerator m to 1 ⊗ m.
  The rational test in `AffinePullbackThreeSmoke` checks both orders
  over ℚ → ℚ² → ℚ⁴ → ℚ⁸ and detects a swap of the two S coordinates.
* [The affine fpqc step][dag-fpqc] transfers module descent using the
  equivalence components of the strong transformation. Here the
  [faithfully flat equivalence](GLCAmitsurModuleCategory.lean) uses
  coactions. [Recovery](GLCAffineCechRecoverySquare.lean) compares
  the associated sheaf maps and [the cocycle](GLCAffineCechSheafCocycle.lean)
  checks the three faces. These checks concern the specified affine
  data. They supply no cross-library equivalence or derived fpqc theorem.

[geometric_numerator](GLCAffineCechNumerator.lean) follows the geometric
comparison from first-projection coordinates through second-projection
cancellation. For t in B ⊗ₐ B the output coefficient is t · (b ⊗ 1).
In `GeometricSlotSmoke` in [check.sh](check.sh), B = ℚ × ℚ,
b = (1,0) and t = 1 ⊗ (0,1). Evaluation at the first and second
components gives 1 on the result and 0 after the overlap ring swap.

[dag-unit]: https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/0f72cbc21799dac75b232d0eaa8e4ca1561ef828/DerivedAlgGeo/AlgebraicGeometry/Modules/Pullback/AffineSpec.lean#L91-L101
[dag-strong]: https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/0f72cbc21799dac75b232d0eaa8e4ca1561ef828/DerivedAlgGeo/AlgebraicGeometry/Modules/Affine/StrongTrans.lean#L436-L457
[dag-comp]: https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/0f72cbc21799dac75b232d0eaa8e4ca1561ef828/DerivedAlgGeo/Algebra/Category/ModuleCat/ChangeOfRings.lean#L75-L85
[dag-fpqc]: https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/0f72cbc21799dac75b232d0eaa8e4ca1561ef828/DerivedAlgGeo/AlgebraicGeometry/Modules/Quasicoherent/Descent/Fpqc.lean#L73-L85

### Targeted scan: Alpöge, Axiom, Harmonic, OpenAI

**Best next candidates after the affine operator trial.** These were
source-checked, not built on this repository's pin.

1. **AxiomMath/Weil for classical fpqc descent.**
   The [QCoh lemma](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/AlgebraicGeometry/Descent/QuasiCoherent/FpqcEffectiveUnconditional.lean)
   has the actual scheme morphism hypotheses `Flat f`, `Surjective f`,
   and `QuasiCompact f` and turns any quasi-coherent descent datum into
   an effective one. It wraps the arbitrary-family result in
   StacksFrontier. The [affine-morphism descent lemma](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/AlgebraicGeometry/Descent/AffineDescentEffective.lean)
   is a separate candidate for gluing an affine total space. Try the
   `G_m` case over an affine base first: descend the module and its
   isomorphisms, check rank-one local freeness descends, and compare the
   resulting frame torsor with the original cocycle. The pinned
   [scalar Amitsur equalizer](GLCAmitsur.lean) now checks the split
   contraction and reflects exactness before base change. No external
   library is needed for the scalar slice or its [extension to
   elements of a given base module](GLCAmitsurModule.lean). The
   [morphism comparison](GLCAmitsurHom.lean) reuses Mathlib's
   `AlgebraTensorModule.lTensor`: it characterizes descent of maps
   between specified scalar extensions. [Compatible isomorphisms](GLCAmitsurIso.lean)
   descend with their inverses by Mathlib faithful-flat reflection of
   injectivity and surjectivity. The [split coaction equalizer](GLCAmitsurCoaction.lean)
   reuses the Amitsur contraction. The [flat reconstruction](GLCAmitsurEffective.lean)
   now reuses pinned Mathlib's `LinearMap.tensorEqLocusEquiv` to
   reconstruct the module and coaction from scalar-extended invariants.
   The [faithfully flat round trip](GLCAmitsurRoundTrip.lean) reuses the
   earlier module equalizer and checks naturality of both comparisons.
   The [two-factor transition](GLCAmitsurOverlap.lean) uses Mathlib
   tensor symmetry and absorbs a scalar through the module action. It
   exchanges the scalar actions and is inverse to itself. The
   [triple tensor checks](GLCAmitsurTriple.lean) verify the diagonal
   and full braid identities in this presentation. The [converse](GLCAmitsurOverlapConverse.lean)
   uses the normalized braid to recover coassociativity; it gives a
   bijection on the two types of data for a fixed module. The
   [overlap-ring action](GLCAmitsurOverlapRing.lean) reuses Mathlib's
   `Module.endTensorEndAlgHom` and proves semilinearity under swapping
   the factors. The [affine scheme square](GLCAffineOverlapScheme.lean)
   reuses Mathlib's tensor-product pushout and the Spec pullback
   comparison. This identifies the geometric overlap and its two
   projections. [Right scalar extension](GLCAffineOverlapModule.lean)
   uses the pinned right-algebra and tensor lift APIs, with a type
   synonym distinguishing the two B-actions. [Factor swap](GLCAffineOverlapSwap.lean)
   lifts the tensor-ring swap using `TensorProduct.congr` and checks
   semilinearity for the actual overlap-ring actions. The
   [linear Čech transition](GLCAffineCechTransition.lean) composes this
   with the right extension and involutive coaction transition.
   [Evaluation pairing descent](GLCAffinePairing.lean) reuses Mathlib's
   mixed-scalar tensor interchange, tensor unit, and the existing linear
   map descent. [The finite-projectivity criterion](GLCAffineFiniteProjective.lean)
   expresses a contraction using Mathlib's linear maps of finite products
   and `Module.Projective.of_split`. [Contraction reflection](GLCFaithfulContraction.lean)
   combines this with base change of pairings and faithfulness on
   linear maps. The [rank-one contraction](GLCRankOneContraction.lean)
   uses Mathlib's tensor balancing and linear maps to reduce the
   check to scalar multiplication. [Rank-one fibers](GLCRankOneFiber.lean)
   reuses Mathlib's rank of a tensor product and the residue field
   of the localization at a prime. [Principal-open charts](GLCRankOneOpen.lean)
   use the unit provided by `IsLocalization.Away.algebraMap_isUnit`
   and tensor cancellation against a linear functional. The
   [invariant pairing](GLCRankOneInvariantPairing.lean) reuses scalar
   Amitsur descent and both effective module recovery isomorphisms.
   [Affine unit cocycles](GLCRankOneUnitCocycle.lean) reuse Mathlib
   tensor-product algebra maps and multiplication to construct the rank-one
   coaction, then reuse the inverse-coaction chart theorem. The converse
   reuses the tensor-product universal property to collapse the triple
   overlap and obtains the inverse via Mathlib’s factor swap.
   [Frame changes](GLCRankOneFrameChange.lean) reuse the effective
   recovery isomorphism to compare the actual multiplication maps after
   descent and extension. [Unit frame changes](GLCRankOneGauge.lean)
   reuse Mathlib’s unit maps and the previous invariant module isomorphism
   to compute the coboundary and its composition on actual sections.
   [Maps in fixed frames](GLCRankOneHom.lean) reuses effective recovery
   and Mathlib’s base extension on linear maps to classify actual maps
   of invariant modules by compatible scalars. [Isomorphisms](GLCRankOneIso.lean)
   use the scalar of the actual inverse map for the inverse unit and the
   unit frame-action formula to identify the gauge orbit. [Framed objects](GLCRankOneFramedObject.lean)
   reuse canonical Amitsur recovery and the coaction/cocycle equivalence
   to obtain an actual cocycle from a chosen frame. [Tensor products](GLCRankOneTensor.lean)
   reuse the tensor comparison for extension of scalars and the faithful
   reflection of bijectivity to obtain an actual tensor isomorphism.
   [Tilde maps](GLCAffineTildeMap.lean) use the pinned Mathlib
   associated presheaf and localization of linear maps directly.
   [Structure-sheaf maps](GLCAffineTildeSheafMap.lean) reuse Mathlib’s
   sectionwise structure-sheaf action and fraction formula for localized
   module scalars, giving actual morphisms in the scheme’s module category.
   [Functoriality](GLCAffineTildeFunctor.lean) uses Mathlib’s localization
   identity/composition lemmas and the universal property of stalks.
   [The affine tilde unit](GLCAffineTildeUnit.lean) reuses Mathlib’s
   localization universal property and local fraction presentations on
   both sides, producing a trivialization with target the actual structure
   sheaf rather than another tilde sheaf. [Pullback of the unit](GLCSchemeModulePullback.lean)
   uses Mathlib’s actual sheaf pushforward and its pullback adjunction
   and the representation of global
   sections by the structure-sheaf module. [Scalar transport](GLCSchemeModuleScalar.lean)
   uses naturality of that adjunction and Mathlib’s natural affine
   global-sections isomorphism to transport the actual endomorphisms.
   [Changes of frame](GLCSchemeFrameChange.lean) reuse global sections
   evaluated at the unit to compare the two actual sheaf isomorphisms,
   then use the scalar transport theorem after pullback.
   [Framed affine base change](GLCAffineFramedBaseChange.lean) uses
   Mathlib’s algebra tensor congruence and right unitor to extend a
   frame and proves independence using the existing frame-change lemmas.
   [Prime-localized base change](GLCAffineLocalizedBaseChange.lean) uses
   Mathlib's universal property of localized modules and the invertibility
   of the images of denominators; it needs no frame hypothesis.
   [The sheaf comparison morphism](GLCAffineTildeBaseChangeMap.lean)
   preserves the existing local fraction presentations and uses the
   actual scheme adjunction to define the map out of pullback.
   [Rank-one agreement](GLCAffineTildeBaseChangeAgreement.lean) checks
   compatibility by evaluating on the global frame generator and applying
   the naturality of the actual adjunction.
   [The algebraic stalk tensor comparison](GLCAffineStalkTensor.lean)
   uses Mathlib’s localized-module/tensor equivalence and tensor base-change
   associativity to identify the two algebraic modules over the local ring.
   [Affine mapping uniqueness](GLCAffineTildeHomUnique.lean) is the injective
   direction of [Stacks Tag 01I7](https://stacks.math.columbia.edu/tag/01I7).
   It reuses Mathlib's local fraction presentations, units on basic
   opens, and unique gluing for the underlying additive sheaf.
   [Local quotient sections](GLCAffineTildeLocalQuotient.lean) reuse the
   actual structure-sheaf units and semilinear module-sheaf restrictions
   to divide a global numerator on every open inside a basic open.
   [Overlap independence](GLCAffineTildeQuotientOverlap.lean) uses
   Mathlib's `LocalizedModule.mk_eq` to refine by an extra basic open
   and sheaf separatedness to recover equality on the whole overlap.
   [Gluing local quotients](GLCAffineTildeQuotientGluing.lean) indexes
   by all presentations of a section and applies Mathlib's unique
   gluing theorem to the underlying additive sheaf.
   [Additivity of gluing](GLCAffineTildeQuotientAdd.lean) uses
   Mathlib's `LocalizedModule.mk_add_mk` and the scalar equations of
   the two target quotient images on a simultaneous chart.
   [Structure-sheaf linearity](GLCAffineTildeQuotientSMul.lean) uses
   Mathlib's local presentations of structure-sheaf sections and
   `LocalizedModule.mk'_smul_mk` for the pointwise scalar action.
   [The induced morphism](GLCAffineTildeFromGlobal.lean) uses actual
   `SheafOfModules` homs with their varying-ring linear components,
   recovers the prescribed map on global numerators, and applies to
   any target module sheaf. The [affine Hom equivalence](GLCAffineTildeHomEquiv.lean)
   uses actual global sections restricted along the constant map and
   records naturality in source and target.
   [Affine pushforward on global sections](GLCAffinePushGlobal.lean) uses
   the pinned pushforward's unchanged section type on the whole space and
   the structure-sheaf map on constants to identify its scalar action.
   [Canonical affine pullback](GLCAffinePullbackHom.lean) uses pinned
   `AlgebraTensorModule.curry` and `lift` for the given algebra instance:
   the tensor mapping property evaluates at `1 ⊗ m`, and the transpose
   of the canonical comparison has exactly this global numerator.
   The resulting Hom bijection proves invertibility without a frame.
   [The natural isomorphism](GLCAffinePullbackNatural.lean) uses pinned
   `AlgebraTensorModule.map` and checks the naturality square by evaluating
   its transpose on every global numerator. The base and module maps
   in the regression are both nonidentity.
   [Composition of scheme-module functors](GLCSchemeModuleComposition.lean)
   uses the pinned pushforward definitions, transport of an adjunction
   on the right, and uniqueness of left adjoints. A section with distinct
   rational coordinates on the inverse image of D(2) is unchanged.
   [Scalar towers](GLCAffinePullbackTower.lean) use pinned tensor
   cancellation as a natural isomorphism for the actual tensor functors,
   and transport the scheme composition comparison along the equality
   of spectrum maps. Regression tests a module with torsion over the
   tower ℤ → ℚ → ℚ × ℚ.
   [The iterated transpose](GLCAffinePullbackCoherence.lean) uses
   the pinned composition of adjunctions and records how the two fraction
   maps and the tensor cancellation act in order.
   [OpenAI Math affine reuse](GLCAffineReuse.lean) ports the cancellation
   argument of [GlobalSectionsDetectMaps](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Affine/GlobalSectionsDetectMaps.lean)
   and the localization transport of [ModuleSquares](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Localized/ModuleSquares.lean).
   The former uses the explicit epi counit from our actual affine Hom
   equivalence; the latter is applied to actual restriction on D(r).
   The upstream quasi-coherence API is not available at our Mathlib pin,
   so this imports no new dependency. [Apache-2.0 terms](licenses/openai-math-Apache-2.0.txt)
   are retained for the port.
   [The affine Čech sheaf transition](GLCAffineCechSheaf.lean) applies
   the actual affine pullback isomorphism to both projections and reuses
   tilde functoriality to lift the checked linear transition.
   [The triple overlap](GLCAffineTripleOverlap.lean) builds its three
   face maps from Mathlib's tensor algebra maps and reuses the
   pushout-to-pullback result for `Spec`.
   [The triple-overlap sheaf transitions](GLCAffineTripleSheaf.lean)
   reuse `pullAlong` to transport endpoints and recover the original
   transition pulled back along each relevant face.
   [The endpoint scalar models](GLCAffineTripleScalar.lean) reuse the
   affine comparison for the three explicit algebra structures on copies
   of the triple tensor ring.
   [The first triple-overlap scalar tower](GLCAffineTripleFirstTower.lean)
   specializes the pinned tensor cancellation and the scheme adjunction
   comparison to the actual algebra inclusions of the 12 face.
   This starts
   from a chosen rank-one frame over a faithfully flat affine cover, not
   arbitrary pullback sheaf comparisons.
   The upstream lemmas are
   not themselves stack-level or derived descent. The external pin is
   Lean 4.34.0-rc2 (Apache-2.0).
2. **OpenAI Math for the affine Picard/Poincaré algebra.**
   [`affineTildeIso`](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/Picard/PoincareBundle/QuasiCoherent.lean)
   identifies an affine line bundle's module sheaf with the tilde of
   its global sections. The [Čech module](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/Picard/PoincareBundle/Affine/CechInvariantQuasiCoherent.lean)
   shows quasi-coherence of the relevant equalizers and invariant
   sheaf. [Framed morphism descent](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/AlgebraicGeometry/Picard/Homomorphisms/FramedModuleHomDescent.lean)
   has a separate effective-epimorphism and frame hypothesis. Use the
   scheme-level affine comparison first; only move to the framed result
   once its hypotheses match. This does not supply the global de Rham
   kernel or Fourier–Mukai equivalence. The external pin is Lean
   4.34.1 (Apache-2.0). Its [manuscript map](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/CONTENTS.md)
   includes restricted GLC in positive characteristic (014) and
   quantum GLC at irrational level (069); neither appears in the
   [Lean catalogue](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/formalization.yaml)
   at this revision. The cohomological Satake-parameter files are not
   factorization geometric Satake.
3. **AxiomMath/BondalThomsen as a secondary Čech reference.** The
   [finite-affine module](https://github.com/AxiomMath/BondalThomsen/blob/9a2bdcdcf6b25710459f7f476c9c62de3039b7bb/BondalThomsen/Cohomology/FiniteAffineCechDerivedIso.lean)
   proves naturality and exactness of a concrete Čech augmentation.
   Its neighboring usual derived comparisons may help when we reach
   global sections; do not import the toric exceptional-collection
   development for an affine lemma. Axiom's
   [Ramanujan–Petersson](https://github.com/AxiomMath/RamanujanPetersson/tree/370925d38490a88e5e8c302ea3a9086279eb8f2b)
   Hecke files implement modular-form operators, not the Ran/Hecke
   correspondence.

**Reuse the verification pattern, not the dependencies.**

- The [community cleanup of Alpöge's GRH sources](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e)
  distinguishes the original branch and the condensed rewrite. The
  [readable rewrite's challenge and Comparator configuration](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
  make a practical template: freeze the statement, then check its
  implementation independently. Its arithmetic Langlands code does
  not discharge our geometric prerequisites. The independent
  [formalization of Alpöge's Jacobian example](https://github.com/alerad/alpoge-lean/tree/b8eec94711a9b73151929b78cbd7cb999a008590)
  is a polynomial/monodromy example, not a replacement for cotangent
  complexes or local-system stacks.
- [Harmonic's public Aristotle repo](https://github.com/harmonic-ai/aristotle/tree/529573063040bb0c2c3f6cf14c8cadf3030ac8d3)
  is a client, and its inspected public
  [Lean IMO files](https://github.com/harmonic-ai/IMO2025/tree/72b62405a176a7eaeadb335a7fa6ee80b6667161)
  do not overlap with these foundations. [AXLE's public client](https://github.com/AxiomMath/axiom-lean-engine/tree/76ea9037b588c836d00465f1799c74b45b2415e7)
  is verification tooling, not reusable foundation proofs. No service
  was called or project code sent to one.
- For the first two candidates, carry only the exact declaration,
  hypotheses and direct imports into the compatibility trial. Check
  pinned Mathlib first; test the smallest transitive slice next. Record
  one failed import or hypothesis mismatch rather than repeatedly
  trying the whole project. For a real port, freeze the proposed GLC
  statement and audit its implementation on the pin before merging.
