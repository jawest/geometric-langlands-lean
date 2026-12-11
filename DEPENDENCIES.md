# Dependency map for categorical geometric Langlands

**Scope:** characteristic zero, global, unramified, de Rham.
This is a project map, not a machine-checked blueprint. Arrows are logical
dependencies; boxes marked **open** may be specified in parallel, but are
not proved by this repository. The five papers are not a partition of the
required foundations.

## The main path

```text
Curve, reductive group and dual, twist conventions
  ├─ Bun_G, D-modules and six operations ──> Whittaker vacuum W
  ├─ derived LocSys_Ǧ ──> QCoh, IndCoh_Nilp and coarsening Ψ
  └─ Ran / Hecke / factorization Satake ──> spectral action on D-mod(Bun_G)

Spectral action + W ──> orbit F : QCoh(LocSys_Ǧ) → D-mod(Bun_G)
  └─ adjoint existence, continuity, enrichment and linearity ──> L_coarse

L_coarse + eventually coconnective on compacts + bounded comparison for Ψ
  ──> L_G : D-mod(Bun_G) → IndCoh_Nilp(LocSys_Ǧ)             [I]

L_G ──┬─ critical-level FLE and localization comparison      [II]
       ├─ Eisenstein / constant-term compatibility          [III]
       └─ categorical duality and adjoints                    [III–IV]
                       └─ conservativity + monadicity + algebra A_G [III–V]
                      ├─ reducible support: parabolic induction [III]
                      └─ irreducible locus: ambidexterity,
                         finite monodromy, multiplicity one  [IV–V]
                          └─ unit O → A_G is an isomorphism ──> equivalence
```

The ordinary orbit construction and tensor laws are checked in
[GLC1Orbit.lean](GLC1Orbit.lean) and
[GLC1MonoidalOrbit.lean](GLC1MonoidalOrbit.lean), with the left-action
adapter in [GLC1LeftOrbit.lean](GLC1LeftOrbit.lean). The
[coarse adjunction and normalization](GLC1Coarse.lean) are checked
**conditionally** on representability. These are the ordinary Hom-set
calculations in I §1.4, not the DG categories or the derived mapping
identity. Every geometric box above remains open here.
The compact-stage lift and comparison are checked with abstract inputs in
[GLC1CompactLift.lean](GLC1CompactLift.lean); the [assumption ledger](COMPACT-LIFT.md)
separates the enriched Ind-extension and geometry.
[GLC1CompactExtension.lean](GLC1CompactExtension.lean) verifies the
ordinary global comparison, assuming an extension and the required
fully faithful restriction. It does not prove that those hypotheses
hold for the enriched functor categories.
The final arrow has a checked ordinary-category counterpart in
[GLCEndpoint.lean](GLCEndpoint.lean): given the left adjoint of the lifted
functor, conservativity and an invertible **adjunction** unit suffice
(GLC V §1.1.4). [GLCUnit.lean](GLCUnit.lean) checks how an invertible algebra unit
induces an invertible adjunction unit and feeds the endpoint, **assuming**
the tensor description carries the algebra unit to the adjunction unit.
The geometric comparison and invertibility of the algebra unit remain open.
[GLCDetection.lean](GLCDetection.lean) derives the open/supported detection
criterion from natural distinguished localization triangles, without
assuming joint conservativity. The actual QCoh localization triangle
and the two isomorphism checks on the unit are not constructed in Lean.

### Paper-level checkpoints

| Paper | What it supplies | Useful verification boundary |
|---|---|---|
| [I](https://arxiv.org/abs/2405.03599) | Constructs the functor. In §1.2 the Hecke action through the Ran category factors through QCoh of the derived local-system stack; §1.3 constructs W as a !-pushforward of a pulled-back exponential D-module. | §1.4 coarse adjoint; §2 proves Theorem 1.6.2 (eventual coconnectivity on compacts); Corollary 1.6.5 lifts through Ψ; §1.7 upgrades to a module functor. The estimate uses the restricted t-exactness input of Theorem 2.3.8. |
| [II](https://arxiv.org/abs/2405.03648) | Fundamental Local Equivalence at critical level and comparison between Kac–Moody localization and the global transform. | Theorem 6.1.4 is the local equivalence; Theorem 18.5.2 is the globalization comparison. Infinite-type IndCoh and factorization categories in the appendices are foundational inputs, not incidental lemmas. |
| [III](https://arxiv.org/abs/2409.07051) | Compatibility with Eisenstein and constant term, plus the needed left adjoint of L_G. | Theorems 14.2.2 and 15.1.2 give compatibility; Theorem 16.1.2 gives the left adjoint and §16.4 identifies the tensor monad. Theorem 17.1.2 gives the equivalence on Eisenstein-generated / reducible-support subcategories. Local Jacquet/Wakimoto arguments use II, although the parabolic correspondences can be developed earlier. Keep lower-rank equivalences explicit. |
| [IV](https://arxiv.org/abs/2409.08670) | Conservativity, cuspidal ambidexterity, and the geometry of the residual algebra on the irreducible locus. | Theorem 1.6.2 gives conservativity; §§2–3 compare adjoints using duality. Corollary 4.2.5 and Proposition 4.2.8 supply a vector bundle with flat connection and finite monodromy. The generic-oper criterion gives an alternative route for cases where its geometry is known. |
| [V](https://arxiv.org/abs/2409.09856) | Finishes multiplicity one, showing the unit into the monad algebra is invertible. | §§0.1 and 1 are the assembly interface. Use local cohomology on the reducible-support side and open restriction on the irreducible side; the pair is conservative. Group and genus reductions are in §§2–3. The three checks worth separating are finite local-system monodromy (e.g. Thm 4.3.2), extension across the reducible boundary (§5.5.2), and vacuum endomorphisms / central translates (§§5–6). Do not assume the general generic-oper contractibility result as an input to the published all-group proof. |

## What can run in parallel

Agree first on the curve and group hypotheses, left/right action order,
which adjoints and functorialities are part of each interface, and
the universe and enrichment conventions. The following work packages
can then make progress without editing each other's files.

| Work package | First deliverable | What it must not claim |
|---|---|---|
| **Categorical core** | The monoidal-opposite left action and its order test are checked. Specify the enriched comparison with the actual spectral action; then isolate what enrichment and presentability must add beyond the ordinary orbit. | An ordinary natural isomorphism is not a DG equivalence. |
| **Automorphic geometry** | State Bun_G and the Hecke and parabolic correspondences with their projections, then check functor variance and a torus example. Record the half-twist and Whittaker inputs separately. | A moduli functor of isomorphism classes is not the stack and loses stabilizers. |
| **Spectral geometry** | Specify derived LocSys, irreducible/reducible loci, and the bounded coarsening comparison as separate interfaces. Use the torus zero-section calculation as a first test. | QCoh on an underived moduli space is not IndCoh with nilpotent singular support. |
| **Proof assembly / simplification** | Extract precise hypotheses of the Barr–Beck reduction and unit comparison from V §1, keeping the reducible and irreducible inputs separate. The ordinary endpoint criterion is checked: an invertible adjunction unit and a conservative right adjoint imply equivalence. The unit-compatible tensor step is now checked conditionally. Joint detection by local cohomology and open restriction is checked given a natural localization triangle. Compare where II and III really enter IV. | A checked formally conditional assembly leaves every open input open. |
| **Verification** | Maintain statement/proof status, pin imports, and independently audit core declarations against [CHECKS.md](CHECKS.md). | Green builds and standard axioms alone do not ensure faithful geometric statements. |

See [FOUNDATIONS.md](FOUNDATIONS.md) for a pinned reuse audit and the first tests.
The likely critical path is the shared enriched category and stack
interfaces, then geometric spectral-action and sheaf-theory
instantiation. Abstract assembly and bounded examples can proceed in
parallel, but cannot be counted as finishing those inputs.

For a shorter human-readable account, work backwards from the unit
`O → A_G`. Write down the weakest inputs the final argument actually uses.
Every time a lemma is replaced rather than merely cited, record exactly
which upstream dependency it removes.
