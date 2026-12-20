import GLCJoinedCover
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace GLCFoundations.Spaces.Resolution
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open EndpointPath (I)
open PathExtension (endpoint)
open LiftWindow (Walk Shade rail Marked Box vertical tone time ordered forgetShade prolong)
open CommaFinal (act)
open Cylinder (Witness)
open SpaceBridge (coneOf)
open FieldStages.Weights.Telescope.Idem
variable {J : Type u} [PartialOrder J] {D E : J ⥤ Kan.{u}}
  {t : SimplexCategoryᵒᵖ} {n : ℕ}

variable {L : Type u} [SmallCategory L] {C : Type u} [SmallCategory C]
variable {B : Type u} [SmallCategory B] {S : SSet.{u+1}}
variable {T : Type u} [SmallCategory T]
section
universe v
variable {R : Type v} [Category.{u} R]
def movePatch (a : Patch C n) (F : C ⥤ R) : Patch R n where
  base := a.base ⋙ F
  tip := F.obj a.tip
  toTip i := F.map (a.toTip i)
  law i j g := (F.map_comp _ _).symm.trans (congrArg F.map (a.law i j g))

theorem sent_node (a : Patch C n) (F : C ⥤ R) (i : Idx (n+1)) :
    F.obj (a.node i) = (movePatch a F).node i := by
  by_cases h : i.val < n+1
  · rw [a.old h,(movePatch a F).old h];rfl
  rw [a.last h,(movePatch a F).last h];rfl

theorem sent_word (a : Patch C n) (F : C ⥤ R) :
    a.word ⋙ F = (movePatch a F).word := by
  refine CategoryTheory.Functor.ext (sent_node a F) ?_
  intro i j f
  change F.map (a.extend f) = eqToHom _ ≫ (movePatch a F).extend f ≫ eqToHom _
  by_cases b : j.val < n+1
  · simp only [Patch.extend,dif_pos b,Functor.map_comp,eqToHom_map,assoc,
      eqToHom_trans_assoc,eqToHom_trans]
    rfl
  by_cases h : i.val < n+1
  · simp only [Patch.extend,dif_neg b,dif_pos h,Functor.map_comp,eqToHom_map,assoc,
      eqToHom_trans_assoc,eqToHom_trans]
    rfl
  simp only [Patch.extend,dif_neg b,dif_neg h,Functor.map_comp,eqToHom_map,assoc,
    eqToHom_trans_assoc,eqToHom_trans]


end
def close {W : L ⥤ C} (c : Cocone W) (x : ComposableArrows L n) : Patch C n where
  base := x ⋙ W
  tip := c.pt
  toTip i := c.ι.app (x.obj i)
  law _ _ f := c.w (x.map f)

def capped {W : L ⥤ C} (c : Cocone W) : EndCap (act W) where
  top := FilteredField.vertex c.pt
  add a := ULift.up (close c a.down).word
  head a := ULift.ext _ _ (close c a.down).first
  tail a := ULift.ext _ _ (close c a.down).tip_eq
  pull f a := ULift.ext _ _ ((close c a.down).pull_word f)


theorem mapped {W : L ⥤ C} (c : Cocone W) (G : C ⥤ Kan.{u}) :
    (capped c).baseCone (SpaceBridge.diagram G) = coneOf (G.mapCocone c) := by
  apply ConeData.ext
  · exact simplicialNerveVertices.injective rfl
  apply NatTrans.ext
  funext t a
  change nerve.map (Transfer.single t.unop.len).op (strict ((close c a.down).word ⋙ G)) = _
  rw [sent_word]; rfl

theorem post_iff {W : L ⥤ C} (c : Cocone W) (G : C ⥤ Kan.{u})
    (v : C ⥤ B) (d : shape B ⟶ nerve.{u}) (e : act v ≫ d = SpaceBridge.diagram G) :
    IsColimitVertex _ ((capped (v.mapCocone c)).baseCone d) ↔
      IsColimitVertex _ (coneOf (G.mapCocone c)) := by
  have u : (capped (v.mapCocone c)).baseCone d = (capped c).baseCone (act v ≫ d) := by
    apply ConeData.ext
    · apply congrArg (d.app _)
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    apply NatTrans.ext
    funext t a
    change _ = nerve.map (Transfer.single t.unop.len).op
      (d.app _ (ULift.up ((close c a.down).word ⋙ v)))
    rw [sent_word]; rfl
  rw [u,← mapped]
  exact congrArg (fun g => IsColimitVertex _ ((capped c).baseCone g)) e |>.to_iff


end GLCFoundations.Spaces.Resolution
