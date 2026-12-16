import GLCSpanUnderHorn
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! # A nonconstant relative join in the nerve of a finite ordinal -/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
namespace GLCFoundations.CoherentNerve.Span.Under

-- The 3-horn missing face 2 lies over the nonconstant chain 3 < 4 < 5 < 6.
-- The two wings start with 0 < 2 and 0 < 1. The retained restrictions
-- in the joined 5-simplices are faces 2, 3 and 5, omitting exactly 4
-- among the parameter faces.
theorem ordinal_horn :
    let X := nerve (Fin 7)
    let t : X _⦋6⦌ := 𝟭 (Fin 7)
    let l := X.δ 1 t
    let r := X.δ 2 t
    let f := X.map (Span.base 3).op l
    let g := X.map (Span.base 3).op r
    let y := X.map (tailBlock 3).op l
    f ≠ g ∧ y.obj 0 ≠ y.obj 3 ∧
      ∃ z : (under f g) _⦋3⦌, (Under.target f g).app _ z = y ∧
        ∀ j : Fin 4, j ≠ 2 →
          X.δ j.succ.succ z.left = X.δ j.succ.succ l ∧
          X.δ j.succ.succ z.right = X.δ j.succ.succ r := by
  intro X t l r f g y
  haveI : SSet.Quasicategory X := inferInstanceAs (SSet.Quasicategory (nerve (Fin 7)))
  have he : X.map (seam 3).op l = X.map (seam 3).op r := by
    rw [seam_face]
    exact (congrFun (X.δ_comp_δ (i := (1 : Fin 6)) le_rfl) t).symm
  let d : (under f g) _⦋3⦌ := ⟨l,r,rfl,rfl,he⟩
  let a : (Λ[3,2] : SSet.{0}) ⟶ under f g := Λ[3,2].ι ≫ SSet.yonedaEquiv.symm d
  let w := Fan.read a
  have h : (w.map (Under.target f g)).Matches y := by
    intro j hj
    exact (congrFun ((Under.target f g).naturality (SimplexCategory.δ j).op) d).symm
  obtain ⟨z,hz,hp⟩ := target_lift f g (i := (2 : Fin 4)) (by decide) (by decide) w y h
  refine ⟨?_,?_,z,hp,?_⟩
  · intro e
    exact (by decide : (2 : Fin 7) ≠ 1) (congrArg (fun b : X _⦋1⦌ => b.obj 1) e)
  · exact (by decide : (3 : Fin 7) ≠ 6)
  intro j hj
  have e : (under f g).δ j z = (under f g).δ j d := hz j hj
  constructor
  · rw [← wing_face,← wing_face]
    exact congrArg Joined.left e
  rw [← wing_face,← wing_face]
  exact congrArg Joined.right e

end GLCFoundations.CoherentNerve.Span.Under
