import GLCRelativeStageCoherent
import GLCRelativeStageTetra

/-! Use the finite-stage comparison on a nonmonic rational arrow. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 230000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J}

namespace Late
open SignedSpan.Rational (line)
open FieldStages.Mapping.Rational (finite_line)
open RightExact ConeTrack CoherentNerve

local instance : IsFiltered (Fin 2) := IsFiltered.of_isTerminal (Fin 2) last
local instance : SimplicialCategory (Ch ℚ) := mappingSimplicialCategory ℚ

private theorem no_stay {X Y Z : Ch ℚ} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z)
    (h : IsEmpty (Track a b c)) (t : Z ⟶ Z) (e : t = 𝟙 Z)
    (w : Track a (b ≫ t) (c ≫ t)) : False := by
  subst t
  rw [comp_id,comp_id] at w
  exact h.false w

theorem needs_transition {j : Fin 2} (p : 0 ⟶ j)
    (w : Track f (g ≫ D.map p) (l ≫ D.map p)) : j ≠ 0 := by
  rintro rfl
  exact no_stay f g l early (D.map p)
    ((congrArg (fun t : (0 : Fin 2) ⟶ 0 => D.map t) (Subsingleton.elim p (𝟙 0))).trans
      (D.map_id 0)) w

abbrev g' : line ⟶ D.obj (0 : Fin 2) := g
abbrev l' : line ⟶ D.obj (0 : Fin 2) := l
abbrev late' : Track f (g' ≫ q.ι.app 0) (l' ≫ q.ι.app 0) := late

theorem lift_signed :
    ∃ j : Fin 2, ∃ p : 0 ⟶ j, ∃ w : Track f (g ≫ D.map p) (l ≫ D.map p),
      j ≠ 0 ∧ w.read ≠ 0 ∧
      ((FiberCone.push ℚ line (q.ι.app j)).app (op ⦋1⦌)).hom
        (trianglePath (C:=Ch ℚ) w.simplex) = late.path := by
  obtain ⟨j,p,w,e,u⟩ := liftTrack (D:=D) (A:=line) (B:=line) (i:=(0 : Fin 2)) (q:=q)
    (colimitOfDiagramTerminal last D) finite_line f g' l' late'
  exact ⟨j,p,w,needs_transition p w,u (no_strict late),by rw [w.recover]; exact e⟩

abbrev incl : q.pt ⟶ D.obj (0 : Fin 2) := (biprod.inl : T ⟶ P)
abbrev top : (rightMaps ℚ q.pt line) _⦋2⦌ := tetra
def walls (r : Fin 3) : (rightMaps ℚ (D.obj (0 : Fin 2)) line) _⦋1⦌ :=
  ((rights line).map incl).app _ ((rightMaps ℚ q.pt line).δ r top)

theorem compatible (r : Fin 3) :
    (rightMaps ℚ q.pt line).δ r top = (FiberCone.rightPush ℚ line (q.ι.app 0)).app _ (walls r) := by
  have e : incl ≫ q.ι.app 0 = 𝟙 q.pt := biprod.inl_fst (X:=T) (Y:=line)
  have a := (rights line).map_comp incl (q.ι.app 0)
  rw [e,(rights line).map_id] at a
  exact congrFun (NatTrans.congr_app a (op ⦋1⦌)) ((rightMaps ℚ q.pt line).δ r top)

theorem lift_tetra :
    ∃ j : Fin 2, ∃ p : 0 ⟶ j, ∃ y : (rightMaps ℚ (D.obj j) line) _⦋2⦌,
      (FiberCone.rightPush ℚ line (q.ι.app j)).app _ y = top ∧
      (∀ r : Fin 3, (mappingNerve ℚ).δ r.castSucc y.val =
        ((FiberCone.rightPush ℚ line (D.map p)).app _ (walls r)).val) ∧
      (mappingNerve ℚ).δ 3 y.val =
        (mappingNerve ℚ).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (Right.point line) :=
  liftRightFaces (D:=D) (A:=line) (i:=(0 : Fin 2)) (n:=1) (q:=q) (colimitOfDiagramTerminal last D) finite_line walls top compatible

end Late

end GLCFoundations.FilteredField.RelativeStage
