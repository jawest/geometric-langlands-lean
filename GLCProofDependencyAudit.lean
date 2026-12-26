import Lean

/- Inspect stored declaration bodies and module edges in a trusted Lean 4.19 environment. -/
namespace ProofAudit
open Lean

abbrev Names := Std.HashSet Name

def sorted (s : Names) : Array Name := s.toArray.qsort Name.lt

structure Reach where
  names : Names := {}
  missing : Names := {}
  axioms : Names := {}
  opaqueRead : Names := {}
  deriving Inhabited

/-- Follow stored expression constants in both type and value of each visited declaration.
    Also follow inductive constructors and recursor groups, as in getUsedConstantsAsSet.
    The root itself is not a seed. -/
def walk (k : Kernel.Environment) (seeds : Array Name) : Reach := Id.run do
  let mut todo := seeds
  let mut r : Reach := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if r.names.contains n then continue
    r := { r with names := r.names.insert n }
    let some c := k.find? n |
      r := { r with missing := r.missing.insert n }
      continue
    match c with
    | .axiomInfo _ => r := { r with axioms := r.axioms.insert n }
    | .opaqueInfo _ => r := { r with opaqueRead := r.opaqueRead.insert n }
    | _ => pure ()
    let edges := match c.value? (allowOpaque := true) with
      | some v => c.type.getUsedConstantsAsSet ++ v.getUsedConstantsAsSet
      | none => c.getUsedConstantsAsSet
    for d in edges do
      if !r.names.contains d then todo := todo.push d
  return r

structure Audit where
  typeDirect : Array Name
  bodyDirect : Array Name
  typeReach : Reach
  bodyReach : Reach

def Audit.extra (r : Audit) : Array Name :=
  (sorted r.bodyReach.names).filter fun n => !r.typeReach.names.contains n

def inspect (env : Environment) (root : Name) : Except String Audit := do
  let k := env.checked.get
  let some c := k.find? root | throw s!"unknown root {root}"
  let some body := c.value? (allowOpaque := true) | throw s!"no stored value for {root}"
  let t := c.type.getUsedConstants
  let v := body.getUsedConstants
  return ⟨t.qsort Name.lt, v.qsort Name.lt, walk k t, walk k v⟩

/-- Module edges, independent of the constant graph. Avoid counting the consumer's
    audit imports against the theorem's module when inspecting imported declarations. -/
def importsOf (env : Environment) (mod : Name) : Except String (Array Name) := do
  if mod == env.mainModule then return env.header.imports.map (·.module)
  let some idx := env.getModuleIdx? mod | throw s!"unknown module {mod}"
  let some data := env.header.moduleData[idx.toNat]? | throw s!"no header for {mod}"
  return data.imports.map (·.module)

def moduleReport (env : Environment) (root : Name) :
    Except String (Name × Array Name × Array Name) := do
  let some _ := env.checked.get.find? root | throw s!"unknown root {root}"
  let owner ← match env.getModuleIdxFor? root with
    | none => pure env.mainModule
    | some idx => match env.header.moduleNames[idx.toNat]? with
      | some m => pure m
      | none => throw s!"no module name for {root}"
  let direct ← importsOf env owner
  let mut todo := direct
  let mut seen : Names := {}
  while !todo.isEmpty do
    let mod := todo.back!
    todo := todo.pop
    if seen.contains mod then continue
    seen := seen.insert mod
    for d in ← importsOf env mod do
      if !seen.contains d then todo := todo.push d
  return (owner, direct, sorted seen)

def report (root : Name) (full := false) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok r := inspect env root | throwError "cannot inspect {root}"
  let .ok (owner, direct, mods) := moduleReport env root | throwError "missing module header"
  logInfo m!"{root} type direct {r.typeDirect}, value direct {r.bodyDirect}"
  for (label, s) in [("type", r.typeReach), ("value", r.bodyReach)] do
    logInfo m!"{label} reached {s.names.size}, missing {sorted s.missing}, axiom leaves {sorted s.axioms}, opaque bodies {sorted s.opaqueRead}"
    if full then logInfo m!"{label} closure {sorted s.names}"
  logInfo m!"value minus type count {r.extra.size}"
  if full then logInfo m!"value minus type {r.extra}"
  logInfo m!"module {owner} imports {direct}, transitive count {mods.size}"
  if full then logInfo m!"module closure {mods}"
  if !r.typeReach.missing.isEmpty || !r.bodyReach.missing.isEmpty then
    throwError "unresolved constants for {root}"

end ProofAudit
