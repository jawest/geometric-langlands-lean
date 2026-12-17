import GLCFlagSubcomplex
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

def overEdge (f : X ⟶ Y) : ConeData (one X) 0 :=
  pack (one X) (n := 0) (edge f)
    ((source_of _).mpr rfl |>.trans (Equiv.apply_symm_apply _ _).symm)

def through (f : X ⟶ Y) : ConeData (one X) 1 :=
  pack (one X) (n := 1) (CoherentNerve.triangle (𝟙 X) f)
    ((source_of _).mpr rfl |>.trans (Equiv.apply_symm_apply _ _).symm)

theorem through_projection (f : X ⟶ Y) : (through f).tip = edge f := by
  rw [← read_tip,through,read_pack,Sums.tail_index]
  exact (triangle_faces (𝟙 X) f).2.1

theorem through_start (f : X ⟶ Y) :
    (under (one X)).δ 1 (through f) = lastCone (one X) := by
  apply read_inj
  change Cocones.read ((through f).pull (SimplexCategory.δ 1)) = _
  rw [read_pull,through,read_pack,lastCone_read,one,Equiv.apply_symm_apply]
  rw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ 2 by
    ext i : 3; fin_cases i <;> rfl]
  refine (triangle_faces (𝟙 X) f).1.trans ?_
  rw [ConeRotation.identity_edge]
  rw [show Cocones.crush 0 0 = SimplexCategory.σ 0 by ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _]
  rfl

theorem through_end (f : X ⟶ Y) :
    (under (one X)).δ 0 (through f) = overEdge f := by
  apply read_inj
  change Cocones.read ((through f).pull (SimplexCategory.δ 0)) = _
  rw [read_pull,through,read_pack,overEdge,read_pack]
  rw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ 1 by
    ext i : 3; fin_cases i <;> rfl]
  exact (triangle_faces (𝟙 X) f).2.2.trans (congrArg edge (Category.id_comp _))

end GLCFoundations.Spaces.Subsets
