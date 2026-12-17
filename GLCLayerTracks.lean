import GLCLayerRim
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
namespace Example
open Square.Rational (N side side_faces actualPath coefficient coefficient_eq C)
open FiberCone.Cospan (line)
open Rational (rim triangleDiagram)

/-- Countably many rational tracks on the very same boundary. -/
abbrev Label := {q : ℚ // q ≠ 0}
abbrev old := Subpresheaf.range (rim ≫ triangleDiagram)

theorem genuine (q : Label) : side q.val ∈ N.nonDegenerate 2 := by
  intro h
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  obtain ⟨a,e⟩ := degenerate_path (C := SquareTotal.Ch ℚ) (side q.val) h
  change actualPath q.val = ((mappingModule ℚ line C).σ 0).hom a at e
  have b := coefficient_eq q.val
  unfold coefficient at b
  dsimp only at b
  rw [e,simplexRead_degenerate] at b
  exact q.property (by simpa using b.symm)

theorem distinct : Function.Injective (fun q : Label => side q.val) := by
  intro p q e
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  have aux {x y : N _⦋2⦌} (a : x = y) :
      HEq (trianglePath (C := SquareTotal.Ch ℚ) x) (trianglePath (C := SquareTotal.Ch ℚ) y) := by
    subst y; rfl
  have v : actualPath p.val = actualPath q.val := eq_of_heq (aux e)
  have h : coefficient p.val = coefficient q.val := by
    unfold coefficient
    rw [v]
  rw [coefficient_eq,coefficient_eq] at h
  exact Subtype.ext h

theorem same (q : Label) : rim ≫ triangleDiagram = rim ≫ SSet.yonedaEquiv.symm (side q.val) := by
  apply SimplicialModule.Boundary.hom_ext
  intro j
  unfold rim triangleDiagram
  rw [face_eval,face_eval]
  fin_cases j
  · exact (side_faces 1).2.1.trans (side_faces _).2.1.symm
  · exact (side_faces 1).2.2.trans (side_faces _).2.2.symm
  exact (side_faces 1).1.trans (side_faces _).1.symm

def tracks : Cells old 2 Label where
  x q := side q.val
  distinct := distinct
  outside j h := genuine j (range_below (rim ≫ triangleDiagram) rim_bound _ h)
  boundary j t θ h := by
    let z : (∂Δ[2] : SSet.{1}).obj t := ⟨ULift.up θ,h⟩
    exact ⟨z,congrFun (NatTrans.congr_app (same j) t) z⟩

theorem infinite : Infinite Label := by
  apply Infinite.of_injective (fun n : ℕ => (⟨(n : ℚ)+1,by positivity⟩ : Label))
  intro i j e
  exact Nat.cast_injective (R := ℚ) (add_right_cancel (congrArg Subtype.val e))

end Example

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
