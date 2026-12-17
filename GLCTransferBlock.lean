import GLCTransferExtra
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}

/-- Reassociate a vertex from the end of the diagram to the front
of the apex block. -/
def single (n : ℕ) : block n 0 ⟶ ⦋n+1⦌ :=
  casesMap (Right.initial n) (Right.tip n) (fun _ _ => Fin.le_last _)

theorem single_front (n : ℕ) : front n 0 ≫ single n = Right.initial n := by
  ext i : 3; exact cases_front _ _ (fun _ _ => Fin.le_last _) i

theorem single_back (n : ℕ) : Cocones.back n 0 ≫ single n = Right.tip n := by
  ext i : 3; exact cases_back _ _ (fun _ _ => Fin.le_last _) i

theorem single_pull (f : ⦋m⦌ ⟶ ⦋n⦌) :
    both f (𝟙 ⦋0⦌) ≫ single n = single m ≫ Right.extend f := by
  ext i : 3
  change val (single n) (val (both _ _) i) = val (Right.extend f) (val (single m) i)
  rcases blocks (p := m) (n := 0) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,single,single,cases_front,cases_front]
    exact (Right.extend_old f i).symm
  rw [both_back,single,single,cases_back,cases_back]
  exact (Right.extend_tip f).symm

def pair (n : ℕ) : block n 1 ⟶ block (n+1) 0 :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val,by
    have h : i.val < 1+n+1+1 := i.isLt
    change i.val < 0+(n+1)+1+1
    omega⟩, fun _ _ h => h⟩

theorem pair_start (n : ℕ) :
    both (𝟙 ⦋n⦌) (SimplexCategory.δ (1 : Fin 2)) ≫ pair n =
    single n ≫ front (n+1) 0 := by
  ext i : 3
  change val (pair n) (val (both _ _) i) = val (front _ _) (val (single n) i)
  rcases blocks (p := n) (n := 0) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,single,cases_front]; rfl
  rw [both_back,single,cases_back]
  fin_cases i; rfl

theorem pair_end (n : ℕ) :
    both (𝟙 ⦋n⦌) (SimplexCategory.δ (0 : Fin 2)) ≫ pair n =
    both (Right.initial n) (𝟙 ⦋0⦌) := by
  ext i : 3
  change val (pair n) (val (both _ _) i) = val (both _ _) i
  rcases blocks (p := n) (n := 0) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,both_front]; rfl
  rw [both_back,both_back]
  fin_cases i; rfl

theorem pair_back (n : ℕ) :
    Cocones.back n 1 ≫ pair n = both (Right.tip n) (𝟙 ⦋0⦌) := by
  ext i : 3
  fin_cases i
  · change _ = val (both (Right.tip n) (𝟙 ⦋0⦌)) (val (front 0 0) 0)
    rw [both_front]; rfl
  change _ = val (both (Right.tip n) (𝟙 ⦋0⦌)) (val (Cocones.back 0 0) 0)
  rw [both_back]; rfl


theorem pair_front (n : ℕ) :
    front n 1 ≫ pair n = Right.initial n ≫ front (n+1) 0 := by
  ext i : 3; rfl

theorem pair_pull (f : ⦋m⦌ ⟶ ⦋n⦌) :
    both f (𝟙 ⦋1⦌) ≫ pair n = pair m ≫ both (Right.extend f) (𝟙 ⦋0⦌) := by
  have l : f ≫ Right.initial n = Right.initial m ≫ Right.extend f := by
    ext i : 3; exact (Right.extend_old f i).symm
  have r : Right.tip m ≫ Right.extend f = Right.tip n := by
    ext i : 3; exact Right.extend_tip _
  have c : front m 1 ≫ both f (𝟙 ⦋1⦌) ≫ pair n =
      front m 1 ≫ pair m ≫ both (Right.extend f) (𝟙 ⦋0⦌) := by
    rw [← assoc,front_both,assoc,pair_front,← assoc (front _ _),pair_front,
      assoc,front_both,← assoc,l,assoc]
  have d : Cocones.back m 1 ≫ both f (𝟙 ⦋1⦌) ≫ pair n =
      Cocones.back m 1 ≫ pair m ≫ both (Right.extend f) (𝟙 ⦋0⦌) := by
    rw [← assoc,back_both,id_comp,pair_back,← assoc,pair_back,both_comp,r,id_comp]
  ext i : 3
  rcases blocks (p := m) (n := 1) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact congrArg (fun z => val z i) c
  exact congrArg (fun z => val z i) d

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
