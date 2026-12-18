import GLCSpaceBridgeCriterion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

def height (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋p⦌ ⟶ ⦋m⦌) : ⦋p⦌ ⟶ ⦋n+m⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨(f.toOrderHom i).val + (g.toOrderHom i).val, by
    have hf : (f.toOrderHom i).val < n+1 := (f.toOrderHom i).isLt
    have hg : (g.toOrderHom i).val < m+1 := (g.toOrderHom i).isLt
    omega⟩,fun i j h => Nat.add_le_add (f.toOrderHom.monotone h) (g.toOrderHom.monotone h)⟩

theorem height_sep (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋p⦌ ⟶ ⦋m⦌) (i j : Fin (p+1))
    (e : (height f g).toOrderHom i = (height f g).toOrderHom j) :
    f.toOrderHom i = f.toOrderHom j ∧ g.toOrderHom i = g.toOrderHom j := by
  have r : (f.toOrderHom i).val + (g.toOrderHom i).val =
      (f.toOrderHom j).val + (g.toOrderHom j).val := congrArg Fin.val e
  rcases le_total i j with h|h <;>
    have a := f.toOrderHom.monotone h <;>
    have b := g.toOrderHom.monotone h <;> omega

/-- Two reindexings are simultaneously split through a bounded domain.
This bounds the dimensions of relations, even on arbitrarily long degeneracies. -/
theorem compress (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋p⦌ ⟶ ⦋m⦌) :
    ∃ l ≤ n+m, ∃ (r : ⦋l⦌ ⟶ ⦋p⦌) (s : ⦋p⦌ ⟶ ⦋l⦌),
      s ≫ r ≫ f = f ∧ s ≫ r ≫ g = g := by
  let h := height f g
  let s := factorThruImage h
  haveI : Epi s := by unfold s;infer_instance
  obtain ⟨r,hr,_⟩ := Cylinder.Cell.section_at (t := op ⦋p⦌)
    (n := (Limits.image h).len) (θ := s) (SimplexCategory.epi_iff_surjective.mp inferInstance) 0
  have t : s ≫ r ≫ h = h := by
    calc
      _ = s ≫ r ≫ s ≫ Limits.image.ι h := by rw [show s ≫ Limits.image.ι h = h from Limits.image.fac h]
      _ = h := by rw [← assoc r,hr,id_comp];exact Limits.image.fac h
  have e (i : Fin (p+1)) := height_sep f g _ i
    (show h.toOrderHom ((s ≫ r).toOrderHom i) = h.toOrderHom i from
      congrArg (fun l : ⦋p⦌ ⟶ ⦋n+m⦌ => l.toOrderHom i) t)
  refine ⟨_,SimplexCategory.len_le_of_mono (f := Limits.image.ι h) inferInstance,r,s,?_,?_⟩
  · ext i : 3;exact (e i).1
  ext i : 3;exact (e i).2

end GLCFoundations.FilteredField.SpaceBridge
