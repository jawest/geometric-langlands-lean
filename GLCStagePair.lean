import GLCStageSections
import Mathlib.CategoryTheory.Category.Preorder

/-! Insert a nonidentity first step over the retract. Later arrows project. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w w'
namespace GLCFoundations.FilteredField.Stage
variable {C : Type u} [Category.{v} C] {Y L : C}
  (r : Y ⟶ L) (s : L ⟶ Y) (q : Y ⟶ Y)
  (hs : s ≫ r = 𝟙 _) (hq : q ≫ r = r)

def sequence (hs : s ≫ r = 𝟙 _) (hq : q ≫ r = r) : ℕ ⥤ C where
  obj _ := Y
  map {i j} _ := if i = j then 𝟙 Y else if j = 1 then q else r ≫ s
  map_id i := if_pos rfl
  map_comp := by
    intro i j k a b
    by_cases h : i = j
    · subst j; simp
    by_cases g : j = k
    · subst k; simp
    have ij := leOfHom a
    have jk := leOfHom b
    rw [if_neg (show i ≠ k by omega),if_neg h,if_neg g,
      if_neg (show k ≠ 1 by omega)]
    by_cases d : j = 1
    · rw [if_pos d,← assoc,hq]
    rw [if_neg d,assoc,← assoc s,hs,id_comp]

def projectionCone (hs : s ≫ r = 𝟙 _) (hq : q ≫ r = r) : Cocone (sequence r s q hs hq) where
  pt := L
  ι :=
    { app := fun _ => r
      naturality := by
        intro i j _
        change (if i = j then 𝟙 Y else if j = 1 then q else r ≫ s) ≫ r = r ≫ 𝟙 L
        rw [comp_id]
        split
        · exact id_comp _
        split
        · exact hq
        rw [assoc,hs,comp_id] }

variable {B : Type w} [Category.{w'} B]

def constant (X : B) : Cocone ((Functor.const ℕ).obj X) :=
  ⟨X,𝟙 _⟩

def constantUniversal (X : B) : IsColimit (constant X) where
  desc d := d.ι.app 0
  fac d i := by
    change 𝟙 X ≫ d.ι.app 0 = d.ι.app i
    have e : 𝟙 X ≫ d.ι.app i = d.ι.app 0 := d.w (homOfLE (Nat.zero_le i))
    rw [id_comp,← e,id_comp]
  uniq d m h := by
    have e : 𝟙 X ≫ m = d.ι.app 0 := h 0
    exact (id_comp m).symm.trans e

def absolute (hs : s ≫ r = 𝟙 _) (hq : q ≫ r = r) (F : C ⥤ B) :
    IsColimit (F.mapCocone (projectionCone r s q hs hq)) := by
  let d := F.mapCocone (projectionCone r s q hs hq)
  have sp : ∀ i, F.map s ≫ d.ι.app i = 𝟙 _ := by
    intro i
    change F.map s ≫ F.map r = _
    rw [← F.map_comp,hs,F.map_id]
  have e : EventuallyFactors d.ι := by
    intro i
    refine ⟨i+2,homOfLE (by omega),F.map s,?_⟩
    change F.map (if i = i+2 then 𝟙 Y else if i+2 = 1 then q else r ≫ s) = F.map r ≫ F.map s
    rw [if_neg (show i ≠ i+2 by omega),if_neg (show i+2 ≠ 1 by omega),F.map_comp]
  have h := transfer d.ι (fun _ => F.map s) sp e (constantUniversal d.pt)
  have b : through d.ι (constant d.pt) = d := by
    unfold through constant
    rw [comp_id]
  rw [b] at h
  exact h

end GLCFoundations.FilteredField.Stage
