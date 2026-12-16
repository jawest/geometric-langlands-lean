import GLCAmitsurConnectionMonoidal

/-!
# Dual connections and the affine invariant comparison

Use the actual linear dual and the previously constructed dual coaction.
The two connection terms have opposite signs. Contraction detects the
derivative of the coevaluation tensor by finite projectivity.
-/

open TensorProduct GLCAmitsurConnection GLCAmitsurConnectionTensor
open GLCAmitsurDual (ev ev_tmul coev onModule onModule_tmul triangle_module coev_unique)
open GLCAmitsurHorizontalCategory

namespace GLCAmitsurConnectionDual
noncomputable section
universe w u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

variable {k : Type w} {A : Type u} [CommRing k] [CommRing A] [Algebra k A]

section Linear
variable {δ : Derivation k A A} {M : Type u} [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M] (C : Connection δ M)

/-- The difference is A-linear in the vector even though neither term is. -/
def differentiate (f : Module.Dual A M) : Module.Dual A M where
  toFun x := δ (f x) - f (C.op x)
  map_add' x y := by simp only [map_add, add_sub_add_comm]
  map_smul' a x := by
    change δ (f (a • x)) - f (C.op (a • x)) = a • (δ (f x) - f (C.op x))
    rw [map_smul, smul_eq_mul, δ.leibniz, C.leibniz, map_add, map_smul, map_smul, smul_sub]
    simp only [smul_eq_mul, mul_comm (f x)]
    abel

def dual : Connection δ (Module.Dual A M) where
  op := {
    toFun := differentiate C
    map_add' := by
      intro f g
      ext x
      simp only [differentiate, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
        add_sub_add_comm]
    map_smul' := by
      intro c f
      ext x
      change δ (c • f x) - c • f (C.op x) = c • (δ (f x) - f (C.op x))
      rw [δ.map_smul, smul_sub] }
  leibniz := by
    intro a f
    ext x
    change δ (a * f x) - a * f (C.op x) = δ a * f x + a * (δ (f x) - f (C.op x))
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (f x), mul_sub]
    abel

theorem dual_apply (f : Module.Dual A M) (x : M) :
    (dual C).op f x = δ (f x) - f (C.op x) := rfl

theorem dual_commute {ε : Derivation k A A} (D : Connection ε M)
    (h : Function.Commute δ ε) (hc : Function.Commute C.op D.op) :
    Function.Commute (dual C).op (dual D).op := by
  intro f
  ext x
  simp only [dual_apply, map_sub, h (f x), hc x]
  abel

theorem evaluation_horizontal :
    Function.Semiconj (ev A M) (product (dual C) C).op (regular δ).op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f x =>
    rw [product_tmul, map_add, ev_tmul, ev_tmul, dual_apply, sub_add_cancel]
    rfl

/-- Contraction carries the tensor operator to the commutator on endomorphisms. -/
theorem contract_derivative (z : M ⊗[A] Module.Dual A M) (y : M) :
    onModule A M ((product C (dual C)).op z) y =
      C.op (onModule A M z y) - onModule A M z (C.op y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, add_sub_add_comm]
  | tmul x f =>
    simp only [product_tmul, map_add, LinearMap.add_apply, onModule_tmul, dual_apply,
      C.leibniz, sub_smul]
    abel

variable [Module.Finite A M] [Module.Projective A M]

theorem coev_horizontal : (product C (dual C)).op (coev A M) = 0 := by
  have he := coev_unique A M (coev A M + (product C (dual C)).op (coev A M)) (by
    ext y
    rw [map_add, LinearMap.add_apply, contract_derivative, triangle_module]
    simp)
  have cancel {G : Type u} [AddCommGroup G] (a b : G) (eq : a + b = a) : b = 0 :=
    add_left_cancel (eq.trans (add_zero _).symm)
  exact cancel (G := M ⊗[A] Module.Dual A M) (coev A M) _ he

theorem coevaluation_horizontal :
    Function.Semiconj (LinearMap.toSpanSingleton A (M ⊗[A] Module.Dual A M) (coev A M))
      (regular δ).op (product C (dual C)).op := by
  intro a
  change δ a • coev A M = (product C (dual C)).op (a • coev A M)
  rw [(product C (dual C)).leibniz, coev_horizontal, smul_zero, add_zero]

end Linear

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {d : Directions k A} {e : Directions k B} (h : Compatible d e)
  [Module.FaithfullyFlat A B] (P : Cover h)
  [Module.Finite B P.obj.carrier] [Module.Projective B P.obj.carrier]

local notation "I" => GLCAmitsurTensor.Inv P.obj
local notation "D" => Module.Dual A I
local notation "U" => Module.Dual B P.obj.carrier

abbrev dualDatum : GLCAmitsurCoaction.Datum A B U := (GLCAmitsurDual.dual P.obj).datum

section Recovery
variable {δ : Derivation k A A} {ε : Derivation k B B}
  (hc : ∀ a, ε (algebraMap A B a) = algebraMap A B (δ a))
  (C : Connection ε P.obj.carrier) (H : Horizontal hc P.obj.datum C)

local notation "L" => descend hc P.obj.datum C H
local notation "j" => GLCAmitsurDual.dualEquiv P.obj

/-- The recovered functional of an invariant dual vector has the
expected derivative. Testing on invariant arguments suffices. -/
theorem dual_one (f : D) :
    j (1 ⊗ₜ[A] (dual L).op f) = (dual C).op (j (1 ⊗ₜ[A] f)) := by
  apply GLCAmitsurDual.check_on_fixed P.obj
  intro x
  change GLCAmitsurDual.dualMap P.obj (1 ⊗ₜ[A] (dual L).op f) x.val =
    (dual C).op (GLCAmitsurDual.dualMap P.obj (1 ⊗ₜ[A] f)) x.val
  rw [dual_apply, ← descend_val hc P.obj.datum C H x, GLCAmitsurDual.dualMap_tmul,
    GLCAmitsurDual.dualMap_tmul, GLCAmitsurDual.dualMap_tmul, one_mul, one_mul, one_mul,
    hc, dual_apply, map_sub]

theorem dualEquiv_horizontal :
    Function.Semiconj j (GLCAmitsurConnection.extend hc (dual L)).op (dual C).op := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b f =>
    have hs (a : B) (g : D) : j (a ⊗ₜ[A] g) = a • j (1 ⊗ₜ[A] g) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [extend_tmul, map_add, hs (ε b), hs b, hs b, (dual C).leibniz,
      dual_one h P hc C H]

include H in
/-- The actual transported dual coaction is horizontal for the
difference formula on the upstairs linear dual. -/
theorem dual_horizontal : Horizontal hc (dualDatum h P) (dual C) := by
  intro g
  obtain ⟨z, rfl⟩ := (j).surjective g
  change GLCAmitsurDual.dualRho P.obj ((dual C).op (j z)) =
    (GLCAmitsurConnection.extend hc (GLCAmitsurConnection.restrict hc (dual C))).op
      (GLCAmitsurDual.dualRho P.obj (j z))
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b f =>
    rw [← dualEquiv_horizontal h P hc C H _, extend_tmul, map_add, map_add,
      GLCAmitsurDual.dualRho_tmul, GLCAmitsurDual.dualRho_tmul,
      GLCAmitsurDual.dualRho_tmul, extend_tmul, dual_one h P hc C H]
    rfl

theorem dualIso_horizontal :
    Function.Semiconj (GLCAmitsurDual.dualIso P.obj) (dual L).op
      (descend hc (dualDatum h P) (dual C) (dual_horizontal h P hc C H)).op := by
  intro f
  exact Subtype.ext (dual_one h P hc C H f)

end Recovery

/-- Dual coaction equipped with both commuting dual operators. -/
def coverDual : Cover h where
  obj := GLCAmitsurDual.dual P.obj
  modk := inferInstanceAs (Module k U)
  ka := inferInstanceAs (IsScalarTower k A U)
  kb := inferInstanceAs (IsScalarTower k B U)
  first := dual P.first
  second := dual P.second
  comm := dual_commute P.first P.second e.comm P.comm
  horizontal₁ := dual_horizontal h P h.first P.first P.horizontal₁
  horizontal₂ := dual_horizontal h P h.second P.second P.horizontal₂

end
end GLCAmitsurConnectionDual
