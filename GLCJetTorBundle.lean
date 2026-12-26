import GLCProjectiveLineBase
import GLCAffineTildeFunctor

/-! Gluing genuine affine tilde modules from frames into the degree −1 twist. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Equalizer
open GLCSchemeModulePullback
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "A" => LaurentPolynomial k
local notation "B" => model k

section
variable {C : Type*} [Category C] [HasPullbacks C] {M N X Y Z W : C}
  (a : M ≅ X) (b : N ≅ Y) {l : W ⟶ X} {r : W ⟶ Y}
  {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback l r f g)
include h in
def framePullback : pullback (a.hom ≫ f) (b.hom ≫ g) ≅ W where
  hom := h.lift (pullback.fst _ _ ≫ a.hom) (pullback.snd _ _ ≫ b.hom)
    (by rw [Category.assoc, Category.assoc]; exact pullback.condition)
  inv := pullback.lift (l ≫ a.inv) (r ≫ b.inv) (by simp [h.w])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply h.hom_ext <;> simp
end

def localPush (i : Side.{u}) (M : ModuleCat.{u} P) : (B).Modules :=
  (push (chartMap k i)).obj (ModuleCat.tilde M)

def localFrame (i : Side.{u}) {M : ModuleCat.{u} P} (e : P ≃ₗ[P] M) :
    localPush k i M ≅ chartPush k i :=
  (push (chartMap k i)).mapIso (GLCAffineTildeFunctor.sheafIso
    (M := M) (N := ModuleCat.of P P) e.symm)

def localSection (i : Side.{u}) {M : ModuleCat.{u} P} (m : M) :
    (localPush k i M).val.obj (op ⊤) :=
  ModuleCat.Tilde.const M m 1 ⊤ (fun _ _ => Submonoid.one_mem _)

theorem on_frame (i : Side.{u}) {M : ModuleCat.{u} P} (e : P ≃ₗ[P] M) (p : P) :
    (localFrame k i e).hom.val.app (op ⊤) (localSection k i (M := M) (e p)) =
      polynomial k i p := by
  have h := GLCAffineTildeFunctor.sheafIso_const (M := M) (N := ModuleCat.of P P)
    e.symm ⊤ (e p) 1 (fun _ _ => Submonoid.one_mem _)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

end
end GLCJet.Excess
