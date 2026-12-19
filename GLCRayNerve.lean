import GLCRayTile
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope (naturals inclusion spine_ext generator)
open FieldStages.Weights.Telescope
open FilteredField (Patch EndCap)
variable {L : ℕ ⥤ Kan.{0}} (q : Cocone L)

def erase : Kan.{0} ⥤ SSet.{0} where
  obj x := x.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev plain : Cocone (L ⋙ erase) := erase.mapCocone q

theorem strict_map {m n : ℕ} (a : ComposableArrows Kan.{0} n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (Spaces.nerve).map f.op (strict a) = strict ((CategoryTheory.nerve Kan.{0}).map f.op a) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  rw [eqToHom_refl,Category.comp_id];rfl

def seq (L : ℕ ⥤ Kan.{0}) : naturals ⟶ Spaces.nerve where
  app _ a := strict (a.down ⋙ L)
  naturality _ _ f := funext (fun x => (strict_map (x.down ⋙ L) (Right.arr f.unop)).symm)

def patch {n : ℕ} (x : ComposableArrows ℕ n) : Patch Kan.{0} n where
  base := x ⋙ L
  tip := q.pt
  toTip i := q.ι.app (x.obj i)
  law _ _ f := q.w (x.map f)

def augment : EndCap (seq L) where
  top := Right.point q.pt
  add a := strict (patch q a.down).word
  head := by
    intro n a
    rw [strict_map,Patch.first];rfl
  tail := by
    intro n a
    rw [strict_map,Patch.tip_eq]
    exact simplicialNerveVertices.injective rfl
  pull := by
    intro n m f a
    rw [strict_map,← Patch.pull_word]
    rfl

abbrev full : ConeData (seq L) 0 := (augment q).baseCone (𝟙 _)
abbrev arrows (L : ℕ ⥤ Kan.{0}) (n : ℕ) := L.map (homOfLE (Nat.le_succ n))

theorem front (L : ℕ ⥤ Kan.{0}) :
    inclusion ≫ seq L = Bridge.sequence (F:=L.obj) (arrows L) := by
  apply spine_ext
  intro i
  rw [Bridge.sequence_gen,NatTrans.comp_app,types_comp_apply,← FieldStages.Weights.Telescope.Ordinal.adjacent_index]
  apply congrArg (@strict Kan.{0} _ _ 1)
  exact ComposableArrows.ext₁ rfl rfl (by simp only [eqToHom_refl,id_comp,comp_id]; rfl)

abbrev short : Bridge.Data (F:=L.obj) (arrows L) 0 :=
  (Cocones.restrict inclusion (front L)).app _ (full q)

theorem adjacent (n : ℕ) :
    (Bridge.extract (short q) n).val = CoherentNerve.triangle (arrows L n) (q.ι.app (n+1)) := by
  change (full q).cells.app _ (inclusion.app _ (generator n)) = _
  rw [← FieldStages.Weights.Telescope.Ordinal.adjacent_index]
  let p := patch q (ComposableArrows.mk₁ (homOfLE (Nat.le_succ n)))
  change Spaces.nerve.map (Idem.Transfer.single 1).op (strict p.word) = _
  rw [show Idem.Transfer.single 1 = 𝟙 ⦋2⦌ from by ext i : 3;fin_cases i <;> rfl,
    op_id,FunctorToTypes.map_id_apply]
  apply congrArg (@strict Kan.{0} _ _ 2)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change (𝟙 _ ≫ arrows L n ≫ 𝟙 _) = 𝟙 _ ≫ arrows L n ≫ 𝟙 _
    rfl
  change (𝟙 _ ≫ q.ι.app (n+1)) ≫ 𝟙 _ = 𝟙 _ ≫ q.ι.app (n+1) ≫ 𝟙 _
  rw [assoc]

end GLCFoundations.Spaces.Ray
