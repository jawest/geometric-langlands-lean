import GLCAmitsurTriple

/-!
# Coactions and explicit affine tensor overlap data

The scalar actions, diagonal and triple identity recover a coaction.
These maps are mutually inverse. This is an explicit tensor presentation,
not a construction of scheme pullbacks or of rank-one descent.
-/

open TensorProduct
open GLCAmitsurOverlap GLCAmitsurTriple
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurOverlapConverse

universe u v w

variable (A : Type u) (B : Type v) (P : Type w)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

local notation "E[" X "]" => (B ⊗[A] X)
local notation "S" => GLCAmitsurTriple.swap A B P
local notation "μ" => GLCAmitsurCoaction.counit A B P

/-- Explicit tensor overlap data. Invertibility follows from the other laws. -/
structure Overlap where
  map : E[P] →ₗ[A] E[P]
  left : ∀ (b : B) x, map (b • x) = rightScalar A B P b (map x)
  right : ∀ (b : B) x, map (rightScalar A B P b x) = b • map x
  diagonal : ∀ x, μ (map x) = μ x
  braid : ∀ x, map.lTensor B (S (map.lTensor B x)) = S (map.lTensor B (S x))

variable (O : Overlap A B P)

/-- Recover the coaction map by inserting the unit in the left factor. -/
noncomputable def rho : P →ₗ[B] E[P] where
  toFun p := O.map (1 ⊗ₜ[A] p)
  map_add' p q := by rw [TensorProduct.tmul_add, map_add]
  map_smul' b p := by
    change O.map (1 ⊗ₜ[A] (b • p)) = b • O.map (1 ⊗ₜ[A] p)
    rw [← rightScalar_tmul, O.right]

@[simp] theorem rho_apply (p : P) : rho A B P O p = O.map (1 ⊗ₜ[A] p) := rfl

theorem inner_swap (x : E[P]) :
    O.map.lTensor B (S (1 ⊗ₜ[A] x)) =
      AlgebraTensorModule.lTensor B B ((rho A B P O).restrictScalars A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => rw [swap_tmul]; rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- The overlap identities imply both coaction laws. -/
noncomputable def toCoaction : GLCAmitsurCoaction.Datum A B P where
  rho := rho A B P O
  counit_rho p := by rw [rho_apply, O.diagonal, GLCAmitsurCoaction.counit_tmul, one_smul]
  coassoc p := by
    have h := O.braid ((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] p))
    rw [swap_tmul] at h
    change O.map.lTensor B (S (1 ⊗ₜ[A] rho A B P O p)) =
      S (1 ⊗ₜ[A] rho A B P O p) at h
    rwa [inner_swap, swap_unit] at h

/-- The forward construction supplies all tensor overlap laws. -/
noncomputable def ofCoaction (D : GLCAmitsurCoaction.Datum A B P) : Overlap A B P where
  map := transition A B P D
  left := transition_left A B P D
  right := transition_right A B P D
  diagonal := counit_transition A B P D
  braid := braid_apply A B P D

theorem toCoaction_ofCoaction_rho (D : GLCAmitsurCoaction.Datum A B P) :
    (toCoaction A B P (ofCoaction A B P D)).rho = D.rho := by
  ext p
  exact transition_unit A B P D p

theorem ofCoaction_toCoaction_map :
    (ofCoaction A B P (toCoaction A B P O)).map = O.map := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b p =>
    change transition A B P (toCoaction A B P O) (b ⊗ₜ[A] p) = _
    rw [transition_tmul]
    have hb : b ⊗ₜ[A] p = b • ((1 : B) ⊗ₜ[A] p) := by
      change b ⊗ₜ[A] p = (b * 1) ⊗ₜ[A] p
      rw [mul_one]
    change rightScalar A B P b (O.map (1 ⊗ₜ[A] p)) = O.map (b ⊗ₜ[A] p)
    rw [hb, O.left]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem datum_ext (D D' : GLCAmitsurCoaction.Datum A B P)
    (h : D.rho = D'.rho) : D = D' := by
  cases D
  cases D'
  cases h
  rfl

private theorem overlap_ext (U V : Overlap A B P) (h : U.map = V.map) : U = V := by
  cases U
  cases V
  cases h
  rfl

theorem toCoaction_ofCoaction (D : GLCAmitsurCoaction.Datum A B P) :
    toCoaction A B P (ofCoaction A B P D) = D :=
  datum_ext A B P _ _ (toCoaction_ofCoaction_rho A B P D)

theorem ofCoaction_toCoaction :
    ofCoaction A B P (toCoaction A B P O) = O :=
  overlap_ext A B P _ _ (ofCoaction_toCoaction_map A B P O)

/-- The bijection between the two types of data on a fixed module. -/
noncomputable def coactionEquiv : GLCAmitsurCoaction.Datum A B P ≃ Overlap A B P where
  toFun := ofCoaction A B P
  invFun := toCoaction A B P
  left_inv := toCoaction_ofCoaction A B P
  right_inv := ofCoaction_toCoaction A B P

/-- No independent invertibility hypothesis is needed for these overlap laws. -/
theorem overlap_involutive : Function.Involutive O.map := by
  rw [← ofCoaction_toCoaction_map A B P O]
  exact transition_involutive A B P (toCoaction A B P O)

end GLCAmitsurOverlapConverse
