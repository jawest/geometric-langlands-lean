import GLCSpanUnderHorn

/-! # The two ordered blocks of a mixed simplex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

abbrev block (p n : ℕ) := ⦋n+p+1⦌
abbrev Idx (p : ℕ) := Fin (p+1)
abbrev val {a b : SimplexCategory} (f : a ⟶ b) := f.toOrderHom

def front (p n : ℕ) : ⦋p⦌ ⟶ block p n :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by have hi : i.val < p+1 := i.isLt; change i.val < n+p+1+1; omega⟩, fun _ _ h => h⟩

def back (p n : ℕ) : ⦋n⦌ ⟶ block p n :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨p+1+i.val, by have hi : i.val < n+1 := i.isLt; change p+1+i.val < n+p+1+1; omega⟩,
    fun _ _ h => Nat.add_le_add_left h _⟩

theorem blocks (x : Idx (n+p+1)) :
    (∃ i, x = val (front p n) i) ∨ (∃ j, x = val (back p n) j) := by
  by_cases h : x.val < p+1
  · exact .inl ⟨⟨x.val,h⟩,rfl⟩
  exact .inr ⟨⟨x.val-(p+1),by change x.val-(p+1) < n+1; omega⟩,
    Fin.ext (show x.val = p+1+(x.val-(p+1)) from by omega)⟩

theorem separated (i : Idx p) (j : Idx n) : val (front p n) i < val (back p n) j :=
  show i.val < p+1+j.val from by omega

def casesMap (a : ⦋p⦌ ⟶ ⦋r⦌) (b : ⦋n⦌ ⟶ ⦋r⦌)
    (h : ∀ i j, val a i ≤ val b j) : block p n ⟶ ⦋r⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => if e : x.val < p+1 then val a ⟨x.val,e⟩
    else val b ⟨x.val-(p+1),by have hx : x.val < n+p+1+1 := x.isLt; change x.val-(p+1) < n+1; omega⟩, by
    intro x y e
    dsimp only
    split <;> split
    · exact (val a).monotone e
    · apply h
    · exact False.elim (by change x.val ≤ y.val at e; omega)
    · exact (val b).monotone (Nat.sub_le_sub_right e _)⟩

@[simp] theorem cases_front (a : ⦋p⦌ ⟶ ⦋r⦌) (b : ⦋n⦌ ⟶ ⦋r⦌) (h) (i : Idx p) :
    val (casesMap a b h) (val (front p n) i) = val a i := by
  simp [casesMap,val,front]

@[simp] theorem cases_back (a : ⦋p⦌ ⟶ ⦋r⦌) (b : ⦋n⦌ ⟶ ⦋r⦌) (h) (i : Idx n) :
    val (casesMap a b h) (val (back p n) i) = val b i := by
  simp [casesMap,val,back]

def both (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) : block p n ⟶ block q m :=
  casesMap (f ≫ front q m) (g ≫ back q m) (fun i j => (separated (val f i) (val g j)).le)

@[simp] theorem both_front (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) (i : Idx p) :
    val (both f g) (val (front p n) i) = val (front q m) (val f i) := by
  rw [both,cases_front]; rfl

@[simp] theorem both_back (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) (i : Idx n) :
    val (both f g) (val (back p n) i) = val (back q m) (val g i) := by
  rw [both,cases_back]; rfl

theorem front_both (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) :
    front p n ≫ both f g = f ≫ front q m := by
  ext i : 3; exact both_front f g i

theorem back_both (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) :
    back p n ≫ both f g = g ≫ back q m := by
  ext i : 3; exact both_back f g i

theorem both_id (p n : ℕ) : both (𝟙 ⦋p⦌) (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext i : 3
  rcases blocks (p := p) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact both_front _ _ i
  exact both_back _ _ i

theorem both_comp (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) (a : ⦋q⦌ ⟶ ⦋r⦌) (b : ⦋m⦌ ⟶ ⦋l⦌) :
    both f g ≫ both a b = both (f ≫ a) (g ≫ b) := by
  ext i : 3
  change val (both a b) (val (both f g) i) = val (both (f ≫ a) (g ≫ b)) i
  rcases blocks (p := p) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [both_front,both_front,both_front]; rfl
  rw [both_back,both_back,both_back]; rfl

end GLCFoundations.CoherentNerve.Cocones
