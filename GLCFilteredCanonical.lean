import GLCFilteredJoin
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

abbrev shape (J : Type u) [SmallCategory J] :=
  SSet.uliftFunctor.{u+1}.obj (CategoryTheory.nerve J)

abbrev vertex (i : J) : (shape J) _⦋0⦌ := ULift.up (ComposableArrows.mk₀ i)
abbrev interval {i j : J} (f : i ⟶ j) : (shape J) _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

theorem strict_map (a : ComposableArrows (Ch k) n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (ambient k).map f.op (strict a) = strict ((nerve (Ch k)).map f.op a) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  rw [eqToHom_refl,Category.comp_id]
  rfl

def nerveDiagram (D : J ⥤ Ch k) : shape J ⟶ ambient k where
  app _ a := strict (a.down ⋙ D)
  naturality _ _ f := funext (fun x => (strict_map (x.down ⋙ D) (Right.arr f.unop)).symm)

def patch (q : Cocone D) (x : ComposableArrows J n) : Patch (Ch k) n where
  base := x ⋙ D
  tip := q.pt
  toTip i := q.ι.app (x.obj i)
  law _ _ f := q.w (x.map f)

def augment (q : Cocone D) : EndCap (nerveDiagram D) where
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

abbrev canonical (D : J ⥤ Ch k) : ConeData (nerveDiagram D) 0 :=
  (augment (colimit.cocone D)).baseCone (𝟙 _)

theorem legs (D : J ⥤ Ch k) (i : J) :
    (canonical D).cells.app _ (vertex i) = edge (leg D i) := by
  change (ambient k).map (Transfer.single 0).op (strict (patch _ (ComposableArrows.mk₀ i)).word) = _
  rw [show Transfer.single 0 = 𝟙 ⦋1⦌ from by ext a : 3; fin_cases a <;> rfl,
    op_id,FunctorToTypes.map_id_apply]
  apply congrArg (@strict (Ch k) _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  let p := patch (colimit.cocone D) (ComposableArrows.mk₀ i)
  change p.extend (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = 𝟙 _ ≫ leg D i ≫ 𝟙 _
  rw [id_comp,comp_id]
  rw [Patch.extend,dif_neg (by decide : ¬ (1 : Fin 2).val < 0+1),
    dif_pos (by decide : (0 : Fin 2).val < 0+1)]
  change (𝟙 _ ≫ leg D i) ≫ 𝟙 _ = _
  rw [id_comp,comp_id]

end GLCFoundations.FilteredField
