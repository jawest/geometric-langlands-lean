import GLCRayConeLift
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.RayCone
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FieldStages.Weights.Telescope (naturals inclusion generator)
open PathExtension EndpointPath
open Rungs (Resolution colored blank)
variable {K S U : SSet.{u+1}} {n : ℕ}

theorem cut_push (R : Resolution K) (p : S ⟶ U) (d : K ⟶ S) :
    cut R d ≫ Spaces.push p (R.ray ≫ d) = Spaces.push p d ≫ cut R (d ≫ p) := rfl

theorem Extension.tested {R : Resolution K} {d : K ⟶ S} (E : Extension R d) (p : S ⟶ U) :
    Relative (target (R.ray ≫ d ≫ p)) (Spaces.push p (R.ray ≫ d))
      (E.extend ≫ Spaces.push p d ≫ cut R (d ≫ p)) :=
  E.retract.post (Spaces.push p (R.ray ≫ d)) (target _) p rfl

def Track {d : K ⟶ S} (x y : ConeData d 0) : Prop :=
  ∃ z : ConeData d 1, (under d).δ 1 z = x ∧ (under d).δ 0 z = y ∧ z.tip = S.σ 0 x.tip

open FilteredField

theorem at_vertex {M : SSet.{u+1}} {d : K ⟶ S} {f g : M ⟶ under d}
    (h : Relative (target d) f g) (x : M _⦋0⦌) :
    Track (d:=d) (f.app _ x) (g.app _ x) := by
  obtain ⟨H,a,b,e⟩ := h
  let t := op ⦋1⦌
  let z : (M ⊗ I : SSet).obj t := (M.σ 0 x,ULift.up (𝟙 ⦋1⦌))
  have h₁ : (M ⊗ I : SSet).δ 1 z = (endpoint M 0).app _ x := by
    refine Prod.ext (Fixed.reflexive M x 1) (ULift.ext _ _ ?_)
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  have h₀ : (M ⊗ I : SSet).δ 0 z = (endpoint M 1).app _ x := by
    refine Prod.ext (Fixed.reflexive M x 0) (ULift.ext _ _ ?_)
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  exact ⟨H.app _ z,
    (congrFun (H.naturality (SimplexCategory.δ 1).op) z).symm.trans
      ((congrArg (H.app _) h₁).trans (congrFun (NatTrans.congr_app a _) x)),
    (congrFun (H.naturality (SimplexCategory.δ 0).op) z).symm.trans
      ((congrArg (H.app _) h₀).trans (congrFun (NatTrans.congr_app b _) x)),
    (congrFun (NatTrans.congr_app e t) z).trans
      (congrFun ((f ≫ target d).naturality (SimplexCategory.σ 0).op) x)⟩

end GLCFoundations.RayCone
