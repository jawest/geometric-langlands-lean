import GLCAmitsurHorizontalCategory
import GLCAmitsurTensor

/-!
# Tensor products of horizontal pairs of connections

The Leibniz sum is balanced, even though the individual operators are
only k-linear. We use the actual tensor coaction and the comparison on
the two invariant submodules.
-/

open CategoryTheory TensorProduct GLCAmitsurConnection GLCAmitsurHorizontalCategory
open GLCAmitsurTensor (Inv recoverTensor recoverTensor_tmul rho_invariant tensorIso tensorIso_tmul)

namespace GLCAmitsurConnectionTensor
noncomputable section
universe w u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type w} {A : Type u} {B : Type v}
  [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

section Product
variable {M N : Type v} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  {δ : Derivation k A A} (C : Connection δ M) (D : Connection δ N)

private def pair : M →+ N →+ M ⊗[A] N where
  toFun m :=
    { toFun := fun n => C.op m ⊗ₜ[A] n + m ⊗ₜ[A] D.op n
      map_zero' := by simp
      map_add' := fun x y => by simp only [map_add, tmul_add, add_add_add_comm] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro n
    change C.op 0 ⊗ₜ[A] n + (0 : M) ⊗ₜ[A] D.op n = 0
    simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro n
    change C.op (x + y) ⊗ₜ[A] n + (x + y) ⊗ₜ[A] D.op n =
      (C.op x ⊗ₜ[A] n + x ⊗ₜ[A] D.op n) + (C.op y ⊗ₜ[A] n + y ⊗ₜ[A] D.op n)
    rw [map_add, add_tmul, add_tmul, add_add_add_comm]

private theorem balanced (a : A) (m : M) (n : N) :
    pair C D (a • m) n = pair C D m (a • n) := by
  change C.op (a • m) ⊗ₜ[A] n + (a • m) ⊗ₜ[A] D.op n =
    C.op m ⊗ₜ[A] (a • n) + m ⊗ₜ[A] D.op (a • n)
  rw [C.leibniz, D.leibniz, add_tmul, tmul_add, tmul_smul, tmul_smul, tmul_smul]
  simp only [TensorProduct.smul_tmul', add_assoc, add_left_comm]

private def sumAdd : M ⊗[A] N →+ M ⊗[A] N :=
  TensorProduct.liftAddHom (pair C D) (balanced C D)

private theorem sumAdd_tmul (m : M) (n : N) :
    sumAdd C D (m ⊗ₜ[A] n) = C.op m ⊗ₜ[A] n + m ⊗ₜ[A] D.op n := rfl

/-- Tensor connection along a single common derivation. -/
def product : Connection δ (M ⊗[A] N) where
  op := {
    toFun := sumAdd C D
    map_add' := map_add (sumAdd C D)
    map_smul' := by
      intro r x
      change sumAdd C D (r • x) = r • sumAdd C D x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul m n =>
        rw [TensorProduct.smul_tmul', sumAdd_tmul, sumAdd_tmul, map_smul,
          smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
  leibniz := by
    intro a x
    change sumAdd C D (a • x) = δ a • x + a • sumAdd C D x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, add_add_add_comm]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', sumAdd_tmul, sumAdd_tmul, C.leibniz, add_tmul,
        smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', add_assoc]

theorem product_tmul (m : M) (n : N) :
    (product C D).op (m ⊗ₜ[A] n) = C.op m ⊗ₜ[A] n + m ⊗ₜ[A] D.op n := rfl

/-- The cross terms match in opposite order. -/
theorem product_commute {δ' : Derivation k A A} (C' : Connection δ' M) (D' : Connection δ' N)
    (hC : Function.Commute C.op C'.op) (hD : Function.Commute D.op D'.op) :
    Function.Commute (product C D).op (product C' D').op := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m n =>
    simp only [product_tmul, map_add, hC m, hD n, add_assoc, add_left_comm, add_comm]

end Product

variable {d : Directions k A} {e : Directions k B}

def baseTensor (M N : Base.{w,u,v} d) : Base.{w,u,v} d where
  carrier := M.carrier ⊗[A] N.carrier
  first := product M.first N.first
  second := product M.second N.second
  comm := product_commute M.first N.first M.second N.second M.comm N.comm

variable [Algebra A B] [IsScalarTower k A B] (h : Compatible d e) (P Q : Cover h)

/-- Expose the tensor carrier for the k-action. -/
abbrev tensorDatum [Module.Flat A B] :
    GLCAmitsurCoaction.Datum A B (P.obj.carrier ⊗[B] Q.obj.carrier) :=
  (GLCAmitsurTensor.tensor P.obj Q.obj).datum

section Diagrams
variable {δ : Derivation k A A} {ε : Derivation k B B}
  (hc : ∀ a, ε (algebraMap A B a) = algebraMap A B (δ a))
  (C : Connection ε P.obj.carrier) (D : Connection ε Q.obj.carrier)
  (H : Horizontal hc P.obj.datum C) (K : Horizontal hc Q.obj.datum D)
local notation "CP" => descend hc P.obj.datum C H
local notation "DQ" => descend hc Q.obj.datum D K

/-- Recovering each factor separately intertwines the extended tensor
operator with the tensor operator on the two original modules. -/
theorem recoverTensor_horizontal [Module.Flat A B] :
    Function.Semiconj (recoverTensor P.obj Q.obj)
      (GLCAmitsurConnection.extend hc (product CP DQ)).op (product C D).op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul p q =>
      rw [extend_tmul, map_add, product_tmul, tmul_add, map_add, recoverTensor_tmul,
        recoverTensor_tmul, recoverTensor_tmul, recoverTensor_tmul, (product C D).leibniz,
        product_tmul, descend_val, descend_val, smul_add]

include H K in
/-- The actual coefficient-multiplying coaction is horizontal. Flat
recovery supplies generators b • (p ⊗ q) for invariant p and q. -/
theorem product_horizontal [Module.Flat A B] :
    Horizontal hc (tensorDatum h P Q) (product C D) := by
  intro x
  obtain ⟨z, rfl⟩ := (recoverTensor P.obj Q.obj).surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul p q =>
      let R := GLCAmitsurTensor.rho P.obj Q.obj
      let E := GLCAmitsurConnection.extend hc (GLCAmitsurConnection.restrict hc (product C D))
      change R ((product C D).op _) = E.op (R _)
      rw [recoverTensor_tmul, (product C D).leibniz, map_add, map_smul, map_smul, map_smul,
        E.leibniz, rho_invariant, extend_tmul, ε.map_one_eq_zero, zero_tmul, zero_add]
      change _ + b • R ((product C D).op _) =
        _ + b • ((1 : B) ⊗ₜ[A] (product C D).op _)
      rw [product_tmul, map_add, tmul_add]
      have hp := rho_invariant P.obj Q.obj ((CP).op p) q
      have hq := rho_invariant P.obj Q.obj p ((DQ).op q)
      rw [descend_val] at hp hq
      rw [hp, hq]

/-- Horizontality on the actual equalizer comparison. -/
theorem tensorIso_horizontal [Module.FaithfullyFlat A B] :
    Function.Semiconj (tensorIso P.obj Q.obj) (product CP DQ).op
      (descend hc (tensorDatum h P Q) (product C D)
        (product_horizontal h P Q hc C D H K)).op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    apply Subtype.ext
    change _ = (product C D).op (tensorIso P.obj Q.obj (p ⊗ₜ[A] q)).val
    rw [product_tmul, map_add, Submodule.coe_add, tensorIso_tmul, tensorIso_tmul,
      tensorIso_tmul, product_tmul, descend_val, descend_val]

end Diagrams

/-- The tensor coaction with both commuting horizontal operators. -/
def coverTensor [Module.Flat A B] : Cover h where
  obj := GLCAmitsurTensor.tensor P.obj Q.obj
  modk := inferInstanceAs (Module k (P.obj.carrier ⊗[B] Q.obj.carrier))
  ka := inferInstanceAs (IsScalarTower k A (P.obj.carrier ⊗[B] Q.obj.carrier))
  kb := inferInstanceAs (IsScalarTower k B (P.obj.carrier ⊗[B] Q.obj.carrier))
  first := product P.first Q.first
  second := product P.second Q.second
  comm := product_commute P.first Q.first P.second Q.second P.comm Q.comm
  horizontal₁ := product_horizontal h P Q h.first P.first Q.first P.horizontal₁ Q.horizontal₁
  horizontal₂ := product_horizontal h P Q h.second P.second Q.second P.horizontal₂ Q.horizontal₂

/-- The canonical invariant comparison is an isomorphism of connection pairs. -/
def invariantTensorIso [Module.FaithfullyFlat A B] :
    baseTensor (fixedObj h P) (fixedObj h Q) ≅ fixedObj h (coverTensor h P Q) :=
  baseIso (M := baseTensor (fixedObj h P) (fixedObj h Q)) (N := fixedObj h (coverTensor h P Q))
    (tensorIso P.obj Q.obj)
    (tensorIso_horizontal h P Q h.first P.first Q.first P.horizontal₁ Q.horizontal₁)
    (tensorIso_horizontal h P Q h.second P.second Q.second P.horizontal₂ Q.horizontal₂)

abbrev scalarDatum (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    GLCAmitsurCoaction.Datum A B B := (GLCAmitsurTensor.scalar A B).datum

section Scalar
variable {δ : Derivation k A A} {ε : Derivation k B B}
  (hc : ∀ a, ε (algebraMap A B a) = algebraMap A B (δ a))

theorem scalar_horizontal :
    Horizontal hc (scalarDatum A B) (regular ε) := by
  intro b
  change ε b ⊗ₜ[A] (1 : B) =
    (GLCAmitsurConnection.extend hc (GLCAmitsurConnection.restrict hc (regular ε))).op
      (b ⊗ₜ[A] (1 : B))
  rw [extend_tmul]
  change _ = _ + b ⊗ₜ[A] ε 1
  rw [ε.map_one_eq_zero, tmul_zero, add_zero]

/-- The unit comparison intertwines the regular scalar derivations. -/
theorem unitIso_horizontal [Module.FaithfullyFlat A B] :
    Function.Semiconj (GLCAmitsurTensor.unitIso A B) (regular δ).op
      (descend hc (scalarDatum A B) (regular ε) (scalar_horizontal hc)).op :=
  fun a => Subtype.ext (hc a).symm

end Scalar

def coverUnit : Cover h where
  obj := GLCAmitsurTensor.scalar A B
  modk := inferInstanceAs (Module k B)
  ka := inferInstanceAs (IsScalarTower k A B)
  kb := inferInstanceAs (IsScalarTower k B B)
  first := regular e.first
  second := regular e.second
  comm := e.comm
  horizontal₁ := scalar_horizontal h.first
  horizontal₂ := scalar_horizontal h.second

def baseUnit (d : Directions k A) : Base.{w,u,u} d where
  carrier := A
  first := regular d.first
  second := regular d.second
  comm := d.comm

/-- When the rings share a universe the units are objects in the same
module universe as the two functors, so the comparison is bundled. -/
def invariantUnitIso {S : Type u} [CommRing S] [Algebra k S] [Algebra A S]
    [IsScalarTower k A S] {s : Directions k S} (hs : Compatible d s)
    [Module.FaithfullyFlat A S] : baseUnit d ≅ fixedObj hs (coverUnit hs) :=
  baseIso (M := baseUnit d) (N := fixedObj hs (coverUnit hs)) (GLCAmitsurTensor.unitIso A S)
    (unitIso_horizontal hs.first) (unitIso_horizontal hs.second)

end
end GLCAmitsurConnectionTensor
