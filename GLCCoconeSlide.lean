import GLCCoconeSimplex

/-! # Collapsing a variable prefix onto the diagram's last vertex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

def crush (p n : ℕ) : block p n ⟶ ⦋p⦌ :=
  casesMap (𝟙 ⦋p⦌) (SimplexCategory.const _ _ (Fin.last p)) (fun i _ => Fin.le_last i)

theorem front_crush (p n : ℕ) : front p n ≫ crush p n = 𝟙 _ := by
  ext i : 3
  change val (crush p n) (val (front p n) i) = _
  rw [crush,cases_front]

theorem back_crush (p n : ℕ) :
    back p n ≫ crush p n = SimplexCategory.const ⦋n⦌ ⦋p⦌ (Fin.last p) := by
  ext i : 3
  change val (crush p n) (val (back p n) i) = _
  rw [crush,cases_back]

theorem both_crush (p : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    both (𝟙 ⦋p⦌) f ≫ crush p n = crush p m := by
  ext i : 3
  change val (crush p n) (val (both _ f) i) = val (crush p m) i
  rcases blocks (p := p) (n := m) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,crush,cases_front,crush,cases_front]; rfl
  rw [both_back,crush,cases_back,crush,cases_back]; rfl

abbrev Time (n : ℕ) := ⦋n⦌ ⟶ ⦋1⦌
abbrev instant (n : ℕ) (i : Fin 2) : Time n := SimplexCategory.const _ _ i

def timed (p : ℕ) (b : Time n) : ⦋n⦌ ⟶ block p n :=
  SimplexCategory.Hom.mk ⟨fun i => if val b i = 0 then val (front p n) (Fin.last p)
    else val (back p n) i, by
    intro i j h
    dsimp only
    split <;> split
    · exact le_rfl
    · exact (separated _ _).le
    · rename_i e f
      exact (e (le_antisymm (((val b).monotone h).trans f.le) (Fin.zero_le _))).elim
    exact (val (back p n)).monotone h⟩

def slide (p : ℕ) (b : Time n) : block p n ⟶ block p n :=
  casesMap (front p n) (timed p b) (by
    intro i j
    change _ ≤ if val b j = 0 then _ else _
    split
    · exact (val (front p n)).monotone (Fin.le_last i)
    exact (separated _ _).le)

theorem front_slide (p : ℕ) (b : Time n) : front p n ≫ slide p b = front p n := by
  ext i : 3
  change val (slide p b) (val (front p n) i) = _
  rw [slide,cases_front]

theorem slide_back (p : ℕ) (b : Time n) (i : Idx n) :
    val (slide p b) (val (back p n) i) =
    if val b i = 0 then val (front p n) (Fin.last p) else val (back p n) i := cases_back _ _ _ i

theorem slide_natural (p : ℕ) (b : Time n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    both (𝟙 ⦋p⦌) f ≫ slide p b = slide p (f ≫ b) ≫ both (𝟙 ⦋p⦌) f := by
  ext i : 3
  change val (slide p b) (val (both _ f) i) = val (both _ f) (val (slide _ _) i)
  rcases blocks (p := p) (n := m) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,slide,cases_front,slide,cases_front,both_front]
  rw [both_back,slide_back,slide_back]
  rw [show val (f ≫ b) i = val b (val f i) from rfl]
  split
  · exact (both_front (𝟙 ⦋p⦌) f (Fin.last p)).symm
  exact (both_back _ _ _).symm

theorem slide_crush (p : ℕ) (b : Time n) : slide p b ≫ crush p n = crush p n := by
  ext i : 3
  change val (crush p n) (val (slide p b) i) = val (crush p n) i
  rcases blocks (p := p) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [slide,cases_front]
  rw [slide_back]
  split
  · rw [crush,cases_front,cases_back]; rfl
  rfl

theorem slide_start (p n : ℕ) : slide p (instant n 0) = crush p n ≫ front p n := by
  ext i : 3
  change val (slide p _) i = val (front p n) (val (crush p n) i)
  rcases blocks (p := p) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [slide,cases_front,crush,cases_front]; rfl
  rw [slide_back,if_pos (show val (instant n 0) i = 0 from rfl),crush,cases_back]; rfl

theorem slide_end (p n : ℕ) : slide p (instant n 1) = 𝟙 _ := by
  ext i : 3
  change val (slide p _) i = i
  rcases blocks (p := p) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [slide,cases_front]
  rw [slide_back,if_neg (show val (instant n 1) i ≠ 0 from (by decide : (1 : Fin 2) ≠ 0))]

end GLCFoundations.CoherentNerve.Cocones
