# Research track: arithmetic shtukas and Langlands

These research notes and the separately checked finite-field example in
item 6 are independent of the de Rham proof. Our target is to test whether the numerical
arithmetic construction can replace a specific dependency of geometric
Langlands with a shorter categorical argument. An arithmetic Langlands
correspondence is a distinct, longer-range target.

## Provenance

[Ulam.ai, *Shtukas over Spec Z: Definition, Calculus and Use*](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf)
(15 December 2026), §§2–5, extracts the following definitions from the
Alpöge–Anonymous–Claude Lean release. Its identification of the extracted
structure with the announced absolute shtuka is an inference, not a name
given to it by the Lean source. For the original declarations, start with
[the source distributed by Andrew Sutherland](https://math.mit.edu/~drew/alpoge-anon-claude/),
project 13, namespace `w357961`:

| Layer | Paper reference | Source anchor |
|---|---|---|
| Distinguished submodules and relative dimension | Definition 2.1 | `P.M52415` (`v747052`); `P.M03434`, `P.M96269` (relative dimension) |
| Valuated lattice, filtrations and metric | Definition 2.6 | `P.M01175`, `P.M81685` |
| Admissible partition paths and entropy pairing | Definition 3.2, Proposition 3.4 | `P.M64137` |
| Gaussian filtered object over a field | Definition 4.1 | `P.M35644` (`w058570`) |
| Scaled lattices and local specializations | Definitions 5.1, 5.2(A4) | `P.M24585`, `P.M52314`, `P.M31031`; `P.M18843` |
| Global arithmetic object | Definition 5.2 | `P.M32461` (`v746865`) |
| Frobenius test | Definition 5.3 | `P.M69616` (`w347031`) |

Sutherland checks the released Lean statements and proofs. That does not
verify the proposed categorical interpretation in §16, let alone a
comparison to geometric Langlands. The paper's §18 also records deliberate
differences between its exposition and source fields. Use the source, not
this summary, as the authority for an exact Lean port.

## Definitions for reuse

Use finite index sets I, J. Write T·S and T⁻¹S for image and inverse image
under the linear map given by a matrix T, acting on the coordinate powers of
one module. The latter notation does not require an invertible matrix.

1. **Linear structure and dimension (§2).** Over a commutative ring R, fix
   an R-module W and a family D(I) of distinguished submodules of W^I.
   Require zero and closure under binary sums, intersections, and matrix
   images and inverse images. A relative dimension r(A,B) takes
   nonnegative extended-real values. It vanishes exactly for A ≤ B, depends
   on B only through A ∩ B, is additive along nested triples, and satisfies
   r(T·A + B,B) = r(A,T⁻¹B). Monotone chains of bounded relative dimension
   must have distinguished limits approached in relative dimension. For
   finite mass set d(A) = r(A,0); then r(A,B) = d(A) − d(A ∩ B).
   In the field model normalize d(W) = 1. Do not assume that arbitrary
   infinite joins of distinguished submodules are ambient algebraic sums.
2. **Filtrations and entropy (§§2–3).** A filtration is a decreasing
   ℝ-indexed family in a valuated lattice, left-continuous by meets,
   exhaustive, separated and with finite second moments on both tails.
   On the index side, take a product of finite sets; a supported path is
   represented on its finite quotient by an increasing left-continuous
   chain of partitions, discrete far left and indiscrete far right.
   Extension of a support is different at t ≤ 0 and t > 0
   (Lemma 3.3): append the discrete and indiscrete partitions,
   respectively. A partition with block masses m has
   H = −∑ m log m (uniform measure on the quotient). Invert the
   decreasing entropy profile to obtain its step quantile q(u).
   Pair paths by ∫ qₓ(u)qᵧ(u) du on the common entropy interval.
   For the covariance formula, use a common support on which every
   partition from one path is comparable to every partition from the
   other. Arbitrary common supports need not give the same pairing.
3. **Object over a field (§4).** A mass-one linear structure with a
   dimension-preserving finite-coordinate permutation action and an
   equivariant assignment F from admissible paths to filtrations.
   The dimension of F(x)ₐ ∩ F(y)ᵦ is the joint upper-tail probability of a
   centered Gaussian pair. For comparable paths its diagonal variances are
   the two entropy norms squared and its off-diagonal entry is the
   entropy pairing. The other laws govern positive rescaling, addition on
   disjoint supports, the special shift isometry and normalized
   replication. Use (O1)–(O7) when porting, not just the Gaussian marginal.
   Constructible submodules are those generated from the filtration steps
   by the operations in item 1, with a version restricted to a given
   support.
4. **Scaled local lattice model (§5.1).** Use a linear structure over ℤ
   with reference lattice o, distinguished closed submodules and lattices
   inside them, additive-in-scaling-parameter order automorphisms σₛ
   of lattices and operators πᵗ on submodules. On lattices πᵗ = σ₋ₜ;
   the scale is fixed by r(σₛ o^I,o^I) = s|I| for s ≥ 0.
   At ℓ multiplication by q ≠ 0 in ℤ acts on closed submodules as
   π^(vℓ(q)). Purity of S ≤ o^I means S ∩ πᵗo^I = πᵗS for t ≥ 0,
   with rank r(S,π¹o^I). The local definition also requires matrix
   compatibilities, metric closure and approximation and an inverse-limit
   lifting axiom (T1–T10); a discrete DVR example does not supply the
   real-scaling and Gaussian parts of the global definition.
5. **Arithmetic object (§5.2).** Start with the object over ℚ. Impose
   multiplicativity of dimension for row/column products of constructibles
   supported on disjoint coordinates, and density of constructibles in the
   symmetric relative-dimension distance. At each prime ℓ, specialize to
   pure submodules of matching rank in the ℓ-typical model; preserve direct sums
   over coordinate blocks and intersections with matrix
   inverse images, with only an inclusion for direct images. The local
   lattice of a finite-step filtration is the join of its specialized
   steps scaled by their indices; the assignment extends continuously.
   For the product inequality (A5), add matrix columns successively
   to a product of filtration steps until the entire ambient power is
   obtained. Sum the local specialization defects with weights log ℓ.
   The bound is an entropy plus log-entry cost, truncated below at zero,
   for nonnegative weights on nonzero entries whose row totals are the
   coordinate codimensions and whose column totals are the successive
   dimension increments. At p the reduction is an object over the
   **algebraic closure** of the prime field; the maps preserve dimensions,
   filtration steps, the action and coordinate sums. The excess of the
   reduction of an image over the image of the reduction is bounded by
   the matching p-local specialization defect. Neither map should be
   silently upgraded to an exact functor.
6. **Shtuka predicate (§5.3).** An arithmetic object passes if for every
   prime p, every finite rectangular matrix T over the geometric residue
   field and every generic distinguished S,
   `d(T · redₚ S) = d(T^(p) · redₚ S)`,
   where T^(p) raises entries to p. This is a numerical test, not a
   specified semilinear isomorphism or descent datum. It is tautological
   if T is restricted to the prime field, so that restriction would lose
   the condition. In the classical finite-dimensional coordinate model,
   Proposition 5.4 identifies the test with being spanned over the
   geometric field by prime-field vectors. For example over
   𝔽₄ take θ² + θ + 1 = 0 and S spanned by (1,θ). The row (θ,1)
   gives dimension 0 on S and its twist (θ²,1) gives dimension 1.

   [ArithmeticShtukaF4.lean](ArithmeticShtukaF4.lean) checks this example
   over 𝔽₂[X]/(X² + X + 1). In `ArithmeticShtuka.F4.image_dimensions`,
   the two dimensions are the finranks of the actual images of the same
   line under the two row matrices. This calculation concerns one
   finite-field line and leaves the general descent criterion open in Lean.
   Run `lake build ArithmeticShtukaF4` separately from the geometric targets.

## Proposed comparison and an early stop test

The most useful idea to test is **recovering categorical information from
numerical tests on all matrix images**, not treating entropy as a replacement
for a sheaf category. In the finite subspace model the converse works
because a matrix can be chosen with any given subspace as kernel. In the
Langlands setting one would need an independently justified family of probes
of comparable strength. A rank alone forgets endomorphisms, extension classes
and derived directions. A no-leg Frobenius condition also does not encode
Hecke modifications with moving legs.

- **First Lean checkpoint:** port the classical instance and the statement
  of Proposition 5.4 against the pinned Mathlib. Check both directions and
  the nontrivial 𝔽₄ failure above. Keep the absolute definitions outside
  the imports of the existing geometric proof. Use the concordance to
  port small source-aligned interfaces rather than import a full archive.
- **Function-field control case:** work with the split torus Gₘ, with a
  precise test category and single-leg Hecke modification; verify that a
  candidate comparison records the local-system and Hecke actions, along
  with composition. For de Rham GLC, require a separate characteristic-zero
  realization and a comparison on a named diagram of the existing torus
  model. A shared use of the word “shtuka” supplies neither comparison.
- **Rank-one stress test:** two nonisomorphic rank-one local systems may
  have the same fibre rank. Ask whether the proposed realization, with its
  actual admissible probes, distinguishes them and detects morphisms.
  If it identifies them, it cannot by itself recover the equivalence;
  add structure or stop the proposed reduction.
- **One higher-rank payoff test:** only after a faithful comparison,
  choose a specific claim, e.g. the unit comparison on the irreducible
  locus in GLC V §1. Identify the existing geometric hypothesis it would
  replace and verify that the new interface proves it without assuming it
  back. Measure the transitive dependency and human-proof savings there
  before targeting general reductive groups.

Definition 16.4 of the paper is a separate categorical proposal: an abelian
category with torsion-free W and additive lengths on the p-killed objects,
using the local hypotheses of Proposition 16.2 and prime-independent ranks
on saturated subobjects. Its generic and special rank structures leave
Gaussian filtrations, real scaling and the product inequality unaccounted
for. The proposed symmetric monoidal lift and its connection to Gestalten
remain research questions. This track does not change the checked
[dependency tree](DEPENDENCIES.md) or claim arithmetic functoriality.
