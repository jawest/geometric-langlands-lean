# Verification notes

The kernel can certify a proof of the wrong statement. Review the mathematical
claim and the Lean derivation as separate checks.

## 1. Check the statement before proving it

- Cite the exact paper, version, and numbered result. Write the mathematical
  statement in prose beside the Lean declaration. For every hypothesis, record
  whether it is a standard input, an earlier theorem, or still open. Check
  quantifier order and universe, characteristic, rank, and ramification
  restrictions. A hypothesis of representability is not a proof of it.
- For GLC I, distinguish the spectral action, its orbit functor, the coarse
  right adjoint, the lift to nilpotent singular support, and the equivalence.
  The ordinary Hom-set normalization in this project is not the enriched
  identity of mapping complexes. Record exactly where enrichment is missing.
  Check variance, direction of adjunction, and the inverse in the
  identification of the image of the spectral unit with the vacuum.
- Review the definitions as well as the theorem. An abstract parameter named
  `LocSys` or `IndCoh` does not define the geometric object. Avoid empty or
  subsingleton models that silently turn the intended theorem into a tautology.
  Try a concrete nontrivial example and edge cases; use them to catch definition
  mistakes, not as a substitute for comparing the general statement.

## 2. Reproduce and audit the proof

- Commit `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. Build
  from a clean checkout on CI, without relying on editor state or an existing
  project build. Mathlib's cache is an optimisation, not a substitute for
  checking our source. Pin the exact commit when reporting results.
- Run `sh check.sh` from the repository root. It builds the project, turns
  warnings into errors for the audit, and checks **transitive** axioms for
  the named public declarations. The accepted baseline is at most
  `propext`, `Classical.choice`, and `Quot.sound`. Reject unexpected axioms,
  including `sorryAx` and native evaluator trust axioms. A grep for
  placeholders is a useful extra check, not an axiom audit.
- For an externally advertised milestone, write a separate challenge statement
  with independently reviewed definitions, and use Lean Comparator on the
  statement and transitive dependencies. Do not mark Comparator as passed
  until it has actually run; it does not replace mathematical review of the
  challenge. See [Comparator](https://github.com/leanprover/comparator) and
  [Palomar's submission guide](https://palomar-registry.org/how-to-submit).

## 3. Keep proofs reviewable

- Use Mathlib interfaces before writing custom categories or adjunctions.
  In categorical goals, first spell out the objects and variance. Make
  implicit arguments explicit or use a typed `change` when elaboration has
  picked the wrong coercion. Check naturality on morphisms, not just agreement
  on objects. In particular, avoid losing the opposite category when
  translating Yoneda formulas.
- Isolate standard simplifications; for a nonterminal `simp` that does
  substantive work, name the relevant rewrite lemmas when practical. Use
  descriptive intermediate lemmas and do not hide difficult searches behind
  global heartbeat increases or giant automation calls. Prefer a local,
  documented exception when a verified proof genuinely needs one.
- Check imports and avoid shadowing definitions. Keep support files, explicit
  hypotheses, prose blueprints, and checked claims distinguishable in the
  README. No copied dependency snippets without a compatible licence and
  attribution. The [Mathlib style guide](https://mathlib.org/contribute/style.html)
  and [Lean axiom reference](https://lean-lang.org/doc/reference/latest/Axioms)
  give more detail.
