# Geometric Langlands in Lean

Early work toward formalizing the characteristic-zero, global, unramified
construction in [Gaitsgory–Raskin, GLC I](https://arxiv.org/abs/2405.03599).
This is **not** a Lean proof of geometric Langlands.

## Exploratory track: shtukas over Spec ℤ

[Definitions and comparison plan](SHTUKAS-OVER-SPEC-Z.md) records the arithmetic
objects extracted from the Alpöge–Anonymous–Claude Lean source, the
Frobenius test, and what a bridge to geometric Langlands would need to
prove. This research track is separate from the checked proof.

[Approaches to try later](SHTUKA-LANGLANDS-APPROACHES.md) lists the proposed
experiments, counterexamples to look for, and model-assisted research workflow.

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

## Second milestone: the orbit of the vacuum

[GLC1Orbit.lean](GLC1Orbit.lean) constructs the ordinary orbit functor
by evaluating a supplied action at the vacuum. It proves functoriality
in the vacuum, derives the unit identification from the action's
unitor, and composes that with the coarse-adjoint construction.
Representability is still an explicit input.

[GLC1MonoidalOrbit.lean](GLC1MonoidalOrbit.lean) connects the construction
to Mathlib's strong monoidal functors into the category of endofunctors.
Mathlib's composition order gives a **right** action: acting by
s ⊗ t acts by s first, then t. The tensor comparison is natural in the vacuum and spectral variables;
its associativity and unit laws follow from the monoidal functor axioms.
The regular right action checks the order of composition. This is not a
construction of the geometric spectral action, and does not identify
the geometric left action with the right-action convention.

## Left-action adapter

[GLC1LeftOrbit.lean](GLC1LeftOrbit.lean) uses Mathlib's monoidal opposite
to model a genuine ordinary left action. It reverses tensor order but
not arrows, so acting by s ⊗ t acts by t first, then s; no braiding is
assumed. The module checks spectral naturality, associativity and both
unit laws, tests the order on the regular action, and passes the left
orbit to the conditional coarse normalization. This still assumes an
action and representability; it does not construct their geometric or
DG versions.

## Compact-stage lift

[GLC1CompactLift.lean](GLC1CompactLift.lean) factors the coarse functor
on a supplied compact-stage category through the inverse of a supplied
equivalence on bounded objects. It checks the natural comparison after
coarsening. [GLC1CompactExtension.lean](GLC1CompactExtension.lean) then
checks the global comparison from an extension of the compact lift,
continuity under coarsening, and fully faithful restriction of continuous
functors. It proves that the comparison restricts to the specified
one and is unique for the chosen extension. The
[assumption ledger](COMPACT-LIFT.md) records which geometric and enriched
inputs are still missing.

## Categorical endpoint

[GLCEndpoint.lean](GLCEndpoint.lean) checks the ordinary-category
counterpart of [GLC V §1.1.4](https://arxiv.org/html/2409.09856#S1.SS1):
if the right adjoint reflects isomorphisms and the adjunction unit is
invertible, the adjunction is an equivalence. The triangle identity
makes the image of the counit invertible, so conservativity makes the
counit invertible. The forward functor of the resulting
automorphic-to-spectral equivalence is definitionally the supplied right
adjoint. Here this models the adjunction with the **lifted** functor as
right adjoint, not the coarse adjunction of GLC I. The proof does not
construct either geometric adjoint or prove conservativity, nor does it
prove multiplicity one.

[GLCUnit.lean](GLCUnit.lean) connects this endpoint to the
[algebra unit in GLC V §1.2.2](https://arxiv.org/html/2409.09856#S1.SS2).
It checks that an invertible algebra unit gives an invertible adjunction
unit **provided** the tensor description explicitly identifies the two maps.
An isomorphism of endofunctors alone is not enough: even the identity
endofunctor of abelian groups has distinct identity and zero natural
endomorphisms. The geometric compatibility and invertibility are inputs.
Neither monad multiplication nor Barr–Beck is needed for this implication;
that does not replace the geometric work of proving the inputs.

## Open and supported detection

[GLCDetection.lean](GLCDetection.lean) checks the triangulated version of
[GLC V §1.3](https://arxiv.org/html/2409.09856#S1.SS3): a morphism is
invertible if and only if both its local-cohomology image and its open
restriction are invertible. Given natural localization triangles, the
two outer maps are invertible and Mathlib's two-out-of-three lemma for
distinguished triangle morphisms handles the middle map. Once the
supported image of the algebra unit is known to be invertible, only the
open test remains. The supported functor models the right adjoint to the
inclusion of supported objects, not ordinary pullback to the closed
substack. The localization triangles and both geometric unit checks
are still inputs.

## First enriched foundation

[GLCMappingComplex.lean](GLCMappingComplex.lean) constructs the
scalar-linear mapping complex between two cochain complexes and checks
that forgetting scalars gives Mathlib's mapping complex. Pre- and
post-composition form a checked bifunctor to complexes of modules. This retains
nonzero cochain degrees: [the one-term example](GLCMappingSingle.lean)
checks a degree −1 cycle that is not a boundary. For a commutative ring
`R`, [evaluation at one](GLCMappingUnit.lean) identifies
`HomComplex(R[0], G)` with `G`, naturally in the cochain complex `G`.
[The derived comparison](GLCMappingUnitDerived.lean) proves that this
fixed-source functor preserves and reflects quasi-isomorphisms in the
target. Its ordinary derived localization is naturally isomorphic to the
identity, with the comparison induced by evaluation at one. This is not
a DG localization or a geometric derived-Hom calculation.
[The cohomology calculation](GLCMappingUnitHomology.lean) realizes the
earlier witness as a nonzero class in Mathlib's cohomology module: the
field appears in degree −1, all other degrees vanish, and ordinary
localization preserves the degree −1 calculation. [The homotopy-class
comparison](GLCFreeSourceHomotopy.lean) identifies maps out of `R[0]`
in the homotopy category with degree-zero cohomology, by an
`R`-linear equivalence. [The derived morphism comparison](GLCFreeSourceDerivedHom.lean)
uses target fractions to show that every ordinary derived morphism out of
`R[0]` is represented by a chain map, and computes the derived morphism
group as degree-zero cohomology of the actual mapping complex.
[The shifted comparison](GLCFreeSourceShiftedHom.lean) identifies maps
from `R[0]` to `G[n]` with that mapping complex's degree-`n` cohomology
for every integer `n`. The original field cycle gives a nonzero shifted
derived map in degree −1, and maps in all other shifts vanish for that
example. [The generator test](GLCFreeSourceGenerator.lean) shows that
these shifted mapping groups jointly detect isomorphisms and zero
objects in the ordinary derived category. [The exact-colimit
comparison](GLCExactColimitHomology.lean) proves at the chain level that
cohomology of complexes of modules commutes with small coproducts and
filtered colimits. [The derived coproduct
comparison](GLCDerivedCoproduct.lean) shows that when coproducts are exact
in the coefficient category, ordinary derived localization preserves
them and the derived category has those coproducts. [The compactness
test](GLCFreeSourceCompact.lean) shows that the additive representable
functor of the free rank-one module in degree zero preserves small
coproducts. This gives an ordinary triangulated compact generator,
not a stable Ind-completion. [The field model](GLCFieldCohomologyModel.lean)
constructs a homotopy equivalence between any cochain complex of
vector spaces and its cohomology with zero differential, and contracts
every acyclic such complex. The choices are objectwise.
[The perfect field case](GLCFieldPerfect.lean) characterizes bounded
finite free representatives by bounded finite-dimensional cohomology.
It gives a split representative classified by its degreewise ranks.
[The basis coproduct](GLCFieldBasisCoproduct.lean) builds each derived
object over a field as a coproduct of one-term fields, with finitely
many summands for perfect objects.
[The finite-support test](GLCCoproductCompactness.lean) characterizes
ordinary compactness for coproducts of a fixed shape, with finite
subcoproduct factorization and closure under finite coproducts and
retracts. [The compact–perfect theorem](GLCFieldCompactPerfect.lean)
uses these results to prove that the compact objects of the ordinary
derived category over a field are exactly the perfect objects.
[The dg model](GLCDgComplexes.lean) retains the full mapping complexes
and their signed composition. Its full split-field restriction includes
by identity on Hom complexes and reaches all objects up to chain
homotopy equivalence. [The H⁰ comparison](GLCDgHZero.lean) checks
composition modulo boundaries, identifies this category with the
homotopy category of complexes, and proves the split inclusion is a dg
quasi-equivalence. [The field localization comparison](GLCFieldDgLocalization.lean)
checks that every field quasi-isomorphism is a chain homotopy equivalence,
so both dg models present the ordinary derived category on H⁰. This does
not yet construct a dg localization or a stable Ind-completion.
[Full Hom-complex invariance](GLCDgMappingInvariance.lean) checks that
pre- and postcomposition by field quasi-isomorphisms induce
quasi-isomorphisms in every degree.
[The linear shift comparisons](GLCDgMappingShift.lean) are isomorphisms
of the full Hom complexes, natural in the unshifted variable. They
check the sign on an odd shift of the source.
[Simultaneous shifting](GLCDgShiftFunctor.lean) gives a strict dg
quasi-equivalence, with the degree-dependent sign checked on the
differential and graded composition.
[The shift-by-sum comparison](GLCDgShiftComposition.lean) is natural on
every graded cochain and satisfies the unit and associativity equations
on its closed degree-zero comparison maps.
[Binary direct sums](GLCDgMappingBiprod.lean) split full Hom
complexes in both variables using actual inclusions and projections.
[Mapping into a cone](GLCDgMappingCone.lean) gives a chain isomorphism
to the cone of postcomposition, natural in the source and, with binary
biproducts, in commuting squares of target arrows. Rational tests in
degrees −2 and −1 check the differential sign and the action of a
nonidentity square.
[Mapping out of a cone](GLCDgSourceCone.lean) identifies the full
linear Hom complex with the cone of precomposition shifted by −1.
With binary biproducts, the comparison is a natural isomorphism on
the product of the opposite arrow category and the target category.
Rational tests in degree −2 check the differential sign and both
projections when the source square and target map vary together.
For a fixed target `K`, precomposition by `φ` on the full mapping
complexes is a quasi-isomorphism if and only if `Hom(Cone(φ),K)` is
acyclic. This criterion only needs a homotopy cofiber for `φ` in the
given linear preadditive category.
[Testing at the cone itself](GLCDgConeContractibility.lean) suffices
to decide the condition for all targets. It holds exactly when the
identity class in `H⁰ Hom(Cone(φ), Cone(φ))` vanishes, equivalently
when the cone is chain contractible.
With a zero object and binary biproducts, the test detects exactly
the maps invertible in the ordinary homotopy category. A successful
test gives an inverse chain map and both inverse homotopies.

[The exact sequence of homotopy classes](GLCDgConeExact.lean) for
`φ : F ⟶ G` and a fixed target `K` is exact at the three interior terms of
`[G,K] → [F,K] → [Cone(φ),K[1]] → [G,K[1]] → [F,K[1]]`.
Here brackets denote maps modulo chain homotopy. The construction uses
the signed cone over a field and permits any shift of `K`.
The boundary is natural in the target. With binary biproducts it sends
`x` to `−(δ ≫ x[1])`, where `δ` is Mathlib's third cone triangle arrow.

[The split-torus calculation](GLC1Torus.lean) proves that invariant
polynomials detect the zero covector in split coordinates over a
commutative test algebra. [The covering test](GLC1TorusDescent.lean)
detects zero for a given module-sheaf section from the tests in
trivializing charts. [The coadjoint calculation](GLC1TorusAssociated.lean)
shows that changes of split torus frame act trivially on covectors.
On a specified trivializing cover, matching covectors therefore glue
uniquely in the free coordinate sheaf.
[The linear comparison](GLC1TorusComparison.lean) preserves this
section across framed covers and computes each refined covector by
restriction. [Restriction along a base arrow](GLC1TorusRestriction.lean)
commutes with gluing and is independent of the chosen chart lifts.
[The affine-line connection](GLC1TorusHorizontal.lean) has exactly
the constant horizontal sections over a characteristic-zero field.
The torus zero-fiber test at one rational point therefore detects
vanishing of a horizontal polynomial covector.
[On the punctured line](GLC1TorusPunctured.lean) the same test works
at any nonzero rational point for horizontal covectors with entries in
the localization `k[X, X⁻¹]`.
[The Kähler differential comparison](GLC1TorusDifferentials.lean)
proves that every relative one-form there is a unique multiple of
`dX`. The localized coordinate derivative gives this coefficient for
each exact form.
[The rank-one logarithmic example](GLC1TorusLogarithmic.lean)
uses the connection form `dX/X`. Its horizontal sections are precisely
`c/X` for scalars `c` in the characteristic-zero base field.
[The Laurent coefficient test](GLC1TorusResidue.lean) treats the form
`r dX/X` for any scalar residue. A nonzero horizontal section exists
exactly for integral residues. In particular the horizontal space at
residue 1/2 over ℚ is zero.
The geometric bundle comparison and identification of the spectral
categories remain open.

[The affine operator test](GLCAffineOperator.lean) reuses Mathlib's
étale base change for Kähler differentials to extend derivations uniquely
through localization. For the polynomial coordinate and the open where
it is invertible, the derivative and multiplication satisfy the Weyl
commutator; the derivative of the inverse is minus its square. This is
not a presentation of all differential operators or D-module descent.

[The affine line-stalk test](GLCAffineLineStalk.lean) uses the actual
associated module sheaf: a chosen rank-one frame identifies its stalk
with the local ring as a module over the base ring. The comparison
preserves fractions, commutes with changes of module frame, and recovers
the germ of the frame vector from the unit. No effective gluing of
frames or equivalence of Picard stacks is assumed or proved.

See [the foundations plan](FOUNDATIONS.md) for the next tests and reuse audit.

## Build

With Elan installed, run:

```sh
lake exe cache get Mathlib.AlgebraicGeometry.Modules.Tilde Mathlib.Algebra.Polynomial.Derivation Mathlib.RingTheory.Etale.Kaehler Mathlib.Algebra.DualNumber Mathlib.Algebra.MvPolynomial.Eval Mathlib.LinearAlgebra.Pi Mathlib.CategoryTheory.Monoidal.End Mathlib.CategoryTheory.Monoidal.Opposite Mathlib.CategoryTheory.Triangulated.Pretriangulated Mathlib.Algebra.Homology.HomotopyCategory.HomComplex Mathlib.Algebra.Category.ModuleCat.Abelian Mathlib.Algebra.Homology.DerivedCategory.HomologySequence Mathlib.Algebra.Homology.SingleHomology Mathlib.Algebra.Homology.ShortComplex.ModuleCat Mathlib.Algebra.Homology.DerivedCategory.Fractions Mathlib.Algebra.Category.ModuleCat.AB Mathlib.CategoryTheory.Abelian.FunctorCategory Mathlib.CategoryTheory.Preadditive.Yoneda.Basic # optional
sh check.sh
```

See [verification notes](CHECKS.md) for what the checks establish and
[reuse decisions](REUSE.md) for source provenance. The [dependency map](DEPENDENCIES.md)
tracks the proof and parallel work packages.

## Next milestones

1. Specify the enrichment and the comparison with the actual symmetric
   spectral action; the ordinary left-action adapter alone does not give it.
2. Set up the enriched adjunction and its geometric inputs: half-twisted
   D-modules, derived LocSys, and the vacuum Poincaré object.
3. Supply the enriched Ind universal property and the hypotheses of the
   ordinary extension comparison, separately from the boundedness estimate
   in Theorem 1.6.2.
