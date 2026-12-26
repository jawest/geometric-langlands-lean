import GLCProofDependencyAudit

namespace GLCProofAuditWitness
def Claim (P : Prop) := P → P
theorem leaf (P : Prop) : Claim P := fun h => h
opaque bridge (P : Prop) : Claim P := leaf P
theorem direct (P : Prop) : Claim P := fun h => h
theorem routed (P : Prop) : Claim P := by as_aux_lemma => exact bridge P
end GLCProofAuditWitness

open Lean ProofAudit
run_cmd do
  let env ← getEnv
  let k := env.checked.get
  let some a := k.find? ``GLCProofAuditWitness.direct | throwError "missing direct"
  let some b := k.find? ``GLCProofAuditWitness.routed | throwError "missing routed"
  unless a.type.equal b.type do throwError "different statements"
  let .ok l := inspect env a.name | throwError "failed direct"
  let .ok r := inspect env b.name | throwError "failed routed"
  unless (← collectAxioms a.name).isEmpty && (← collectAxioms b.name).isEmpty do
    throwError "unexpected axioms"
  unless l.typeDirect == r.typeDirect && sorted l.typeReach.names == sorted r.typeReach.names &&
      l.typeDirect == #[``GLCProofAuditWitness.Claim] do throwError "type mismatch"
  unless l.extra.isEmpty && r.bodyDirect == #[`GLCProofAuditWitness.routed._proof_1] &&
      r.extra == (#[`GLCProofAuditWitness.routed._proof_1, ``GLCProofAuditWitness.bridge, ``GLCProofAuditWitness.leaf].qsort Name.lt) &&
      r.bodyReach.opaqueRead.contains ``GLCProofAuditWitness.bridge do
    throwError "wrong transitive proof difference"
  unless (walk k #[`GLCProofAuditWitness.missing]).missing.contains `GLCProofAuditWitness.missing &&
      (match inspect env ``Nat with | .error _ => true | .ok _ => false) do throwError "missing or valueless root hidden"
  let .ok ma := moduleReport env a.name | throwError "missing module A"
  let .ok mb := moduleReport env b.name | throwError "missing module B"
  unless ma == mb do throwError "unexpected import difference"
  let .ok (own, _, deps) := moduleReport env ``Nat.add_comm | throwError "no imported owner"
  unless own != env.mainModule && !deps.contains `Lean do throwError "consumer leakage"
  let .ok c := inspect env ``Nat.add_comm | throwError "missing imported theorem"
  unless c.bodyReach.names.contains ``Nat.succ_add && c.bodyReach.missing.isEmpty do
    throwError "imported value traversal failed"
  logInfo m!"PASS equal statements, empty axioms, equal imports, direct and transitive difference"
  logInfo m!"PASS missing and valueless controls, imported Nat.add_comm owner {own}, {deps.size} imports"
  report a.name
  report b.name
  logInfo m!"extra {r.extra}"
