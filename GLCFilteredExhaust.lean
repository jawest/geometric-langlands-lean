import GLCFilteredWindow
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

open Assembly.Union

def box {I : Type u} (w : I ↪ ℕ) (d : ℕ) : Finset I :=
  ((Set.finite_Iic d).preimage w.injective.injOn).toFinset

theorem mem_box {I : Type u} (w : I ↪ ℕ) (d : ℕ) (i : I) : i ∈ box w d ↔ w i ≤ d :=
  Set.Finite.mem_toFinset _

def windows (v : J ↪ ℕ) (w : Ar J ↪ ℕ) : Tower (shape J) where
  dom d := window (box v d) (box w d)
  mono := by
    intro i j h t x hx
    exact ⟨fun a => (mem_box _ _ _).mpr (((mem_box _ _ _).mp (hx.1 a)).trans h),
      fun a b f => (mem_box _ _ _).mpr (((mem_box _ _ _).mp (hx.2 a b f)).trans h)⟩
  exhaust := by
    intro t x
    let L := Idx t.unop.len
    let obj : L → ℕ := fun a => v (x.down.obj a)
    let ar : Ar L → ℕ := fun e => w (label (x.down.map e.2.2))
    obtain ⟨i,p⟩ := (Set.finite_range obj).bddAbove
    obtain ⟨j,q⟩ := (Set.finite_range ar).bddAbove
    exact ⟨max i j,fun a => (mem_box _ _ _).mpr (le_max_of_le_left (p ⟨a,rfl⟩)),
      fun a b f => (mem_box _ _ _).mpr (le_max_of_le_right (q ⟨⟨a,b,f⟩,rfl⟩))⟩

theorem piece (D : J ⥤ Ch k) (W : (shape J).Subcomplex) :
    Assembly.HasColimit (W.ι ≫ nerveDiagram D) := by
  apply Tower.small_colimit
  intro i
  exact small_of_injective (f := fun x : (W : SSet).nonDegenerate i => x.val.val.down)
    (fun _ _ e => Subtype.ext (Subtype.ext (ULift.ext _ _ e)))

end GLCFoundations.FilteredField
