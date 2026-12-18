import GLCSpaceBridgeParameters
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

open Transfer (single)
def reassoc (p n : ℕ) : block p (n+1) ⟶ block (p+1) n :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val,by
    have h : i.val < n+1+p+1+1 := i.isLt
    change i.val < n+(p+1)+1+1
    omega⟩, fun _ _ h => h⟩

theorem reassoc_left (p n : ℕ) :
    front p (n+1) ≫ reassoc p n = Right.initial p ≫ front (p+1) n := by
  ext i : 3;rfl

theorem reassoc_right (p n : ℕ) :
    back p (n+1) ≫ reassoc p n = both (Right.tip p) (𝟙 ⦋n⦌) := by
  ext i : 3
  rcases blocks (p := 0) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · change _ = val (both (Right.tip p) (𝟙 ⦋n⦌)) (val (front 0 n) i)
    rw [both_front];fin_cases i;rfl
  change _ = val (both (Right.tip p) (𝟙 ⦋n⦌)) (val (back 0 n) i)
  rw [both_back]
  apply Fin.ext
  change p+1+(0+1+i.val) = p+1+1+i.val
  omega

theorem reassoc_lead (p n : ℕ) :
    both (𝟙 ⦋p⦌) (front 0 n) ≫ reassoc p n = single p ≫ front (p+1) n := by
  ext i : 3
  change val (reassoc p n) (val (both _ _) i) = val (front _ _) (val (single p) i)
  rcases blocks (p := p) (n := 0) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,Transfer.single,cases_front];rfl
  rw [both_back,Transfer.single,cases_back];fin_cases i;rfl

theorem reassoc_drop (p n : ℕ) :
    both (𝟙 ⦋p⦌) (back 0 n) ≫ reassoc p n = both (Right.initial p) (𝟙 ⦋n⦌) := by
  ext i : 3
  change val (reassoc p n) (val (both _ _) i) = val (both _ _) i
  rcases blocks (p := p) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,both_front];rfl
  rw [both_back,both_back]
  apply Fin.ext
  change p+1+(0+1+i.val) = p+1+1+i.val
  omega

theorem reassoc_pull (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    both f (Span.shift g) ≫ reassoc p n = reassoc q m ≫ both (Right.extend f) g := by
  have l : f ≫ Right.initial p = Right.initial q ≫ Right.extend f := by
    ext i : 3;exact (Right.extend_old f i).symm
  have r : Right.tip q ≫ Right.extend f = Right.tip p := by ext i : 3;exact Right.extend_tip _
  have c : front q (m+1) ≫ both f (Span.shift g) ≫ reassoc p n =
      front q (m+1) ≫ reassoc q m ≫ both (Right.extend f) g := by
    rw [← assoc,front_both,assoc,reassoc_left,← assoc (front _ _),reassoc_left,
      assoc,front_both,← assoc,l,assoc]
  have d : back q (m+1) ≫ both f (Span.shift g) ≫ reassoc p n =
      back q (m+1) ≫ reassoc q m ≫ both (Right.extend f) g := by
    rw [← assoc,back_both,assoc,reassoc_right,← assoc (back _ _),reassoc_right,
      ← both_zero,both_comp,both_comp,r,id_comp,id_comp,comp_id]
  ext i : 3
  rcases blocks (p := q) (n := m+1) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact congrArg (fun z => val z i) c
  exact congrArg (fun z => val z i) d

end GLCFoundations.FilteredField.SpaceBridge
