import GLCStairsNormal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.Stairs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m : ℕ}

variable {J : Type u} [SmallCategory J] [IsFiltered J] [CountableCategory J]
open Ladder.Window

/-- Fresh apexes even when J has a single object with parallel endomorphisms. -/
def diag (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J] :
    ℕ ⥤ J × ℕ where
  obj := top J
  map f := ((Ladder.sequence J).map f,f)
  map_id _ := Prod.ext ((Ladder.sequence J).map_id _) rfl
  map_comp f g := Prod.ext ((Ladder.sequence J).map_comp f g) rfl

def axis (J : Type u) [SmallCategory J] [IsFiltered J] [CountableCategory J] :
    naturals ⟶ shape (J × ℕ) where
  app _ x := ULift.up (x.down ⋙ diag J)
  naturality _ _ _ := rfl

theorem projects : axis J ≫ Capped.forgetTime J = Ladder.Slice.inclusion J := rfl

theorem tip_step (i : ℕ) (p : Inside (i+1) (top J i)) :
    (diag J).map (homOfLE (Nat.le_succ i)) = toTop _ p := by
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  change (Ladder.sequence J).map (homOfLE (Nat.le_succ i)) = (toTop _ p).1
  rw [old (i+1) p (Nat.lt_succ_self i) (apex (win J i) (Ladder.listing J i))]
  exact CategoryTheory.Functor.ofSequence_map_homOfLE_succ (Ladder.step (Ladder.listing J)) i

theorem step_axis (i : ℕ) :
    (axis J).app _ (inclusion.app _ (generator i)) =
      ((tower J).dom (i+1)).ι.app _
        ((cap J (i+1)).add (((tower J).inc i).app _ (cap J i).top)) := by
  rw [← FieldStages.Weights.Telescope.Ordinal.adjacent_index]
  apply ULift.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
  let x := ((tower J).inc i).app _ (cap J i).top
  let p := word (i+1) (n:=0) x
  change (diag J).map (homOfLE (Nat.le_succ i)) =
    p.extend (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))
  rw [Patch.extend,dif_neg (show ¬ (1 : Fin 2).val < 0+1 by decide),
    dif_pos (show (0 : Fin 2).val < 0+1 by decide)]
  exact (tip_step i (x.property.1 0)).trans (by
    change toTop _ (x.property.1 0) = (𝟙 _ ≫ toTop _ (x.property.1 0)) ≫ 𝟙 _
    rw [id_comp,comp_id])

end GLCFoundations.Stairs
