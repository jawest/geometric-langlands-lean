import GLCAmitsurWordDG
import GLCAmitsurCupTest

/-! Three odd cochains on the Gaussian cover. Each one is
supported exactly on length-one words leaving a specified simplex
dimension and changing dimension. Only the cut (1,1,1) can contribute. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWordDGTest
open GLCAmitsurWordDG
open GLCAmitsurWord GLCAmitsurCup GLCAmitsurBarCycles
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}



def arrow (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) (s : ℕ) : Maps B X X :=
  fun i j w => if i.len = s ∧ i.len ≠ j.len ∧ len w = 1 then
    diagonal ((diagramOf B X).map (comp w)) else 0

theorem arrow_ok (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) (s : ℕ) :
    Admissible 1 (arrow B X s) := by
  refine ⟨?_,?_,?_⟩
  · intro i j w
    unfold arrow
    split
    · exact diagonal_slot _ _ _
    · exact Submodule.zero_mem _
  · intro i j w h
    have t : ∀ {i j} {v : Word i j}, Deg v → 0 < len v := by
      intro i j v hv
      cases hv <;> simp [len]
    cases h with
    | first w =>
      cases w <;> simp [arrow,len]
    | later a h =>
      have z := t h
      rw [arrow,if_neg]
      simp only [len]; omega
  · intro i j w
    unfold arrow
    split
    next h =>
      rw [h.2.2]
      exact diagonal_support _
    · intro m n _
      rfl

def component (B : Type u) [CommRing B] [Algebra A B] (X : Complex A) (s : ℕ) :
    productPart B X X 1 := ⟨arrow B X s,arrow_ok B X s⟩

abbrev α : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ 1
abbrev β : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.const _ _ 2
abbrev γ : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ 1
abbrev path := cons α (cons β (cons γ (nil _)))

variable (B) (X)
def innerFirst (s t : ℕ) : productPart B X X 3 :=
  (canonical A B).mul X X X 1 2 (component B X 2)
    ((canonical A B).mul X X X 1 1 (component B X t) (component B X s))

def outerFirst : productPart B X X 3 :=
  (canonical A B).mul X X X 2 1
    ((canonical A B).mul X X X 1 1 (component B X 2) (component B X 1)) (component B X 0)

theorem match_orders : innerFirst B X 0 1 = outerFirst B X := by
  apply Subtype.ext
  exact convolution_assoc (component B X 2) (component B X 1) (component B X 0)

theorem dot_diagonal {D E F : Complex A} (x : D ⟶ E) (y : E ⟶ F) :
    dot 0 (diagonal x) (diagonal y) = diagonal (x ≫ y) := by
  funext m n
  rw [dot,show ((m:ℤ)+0).toNat = m by omega,diagonal_apply]
  by_cases h : m = n
  · subst n; rw [diagonal_apply,diagonal_apply,HomologicalComplex.comp_f]
  · simp [diagonal,h]

theorem inner_word :
    (innerFirst B X 0 1).val _ _ path =
      -diagonal ((diagramOf B X).map α ≫ (diagramOf B X).map β ≫ (diagramOf B X).map γ) := by
  change cup true 2 (arrow B X 2) (cup true 1 (arrow B X 1) (arrow B X 0)) _ _ path = _
  simp [cup,cuts,path,prefixRow,sg,arrow,len,comp,neg_dot,dot_neg,dot_diagonal,Category.assoc]

theorem swap : (innerFirst B X 1 0).val _ _ path = 0 := by
  change cup true 2 (arrow B X 2) (cup true 1 (arrow B X 0) (arrow B X 1)) _ _ path = _
  simp [cup,cuts,path,prefixRow,sg,arrow,len]

theorem transport (s) (m n : ℕ) :
    ((tensorActions B X).act ⦋0⦌ s).f m ≫ (innerFirst B X 0 1).val _ _ path m n =
      (outerFirst B X).val _ _ path m n ≫ ((tensorActions B X).act ⦋1⦌
        (changeOf A B γ (changeOf A B β (changeOf A B α s)))).f n := by
  have h := (along_iff _ _ _ _).mp ((innerFirst B X 0 1).property.1 _ _ path) s m n
  rw [show comp path = α ≫ β ≫ γ by simp [path,comp],change_comp,change_comp] at h
  rw [← match_orders]
  exact h

/-- Independent evaluation of the second bracketing, without invoking associativity. -/
theorem outer_word :
    (outerFirst B X).val _ _ path =
      -diagonal ((diagramOf B X).map α ≫ (diagramOf B X).map β ≫ (diagramOf B X).map γ) := by
  change cup false 1 (cup true 1 (arrow B X 2) (arrow B X 1)) (arrow B X 0) _ _ path = _
  simp [cup,cuts,path,prefixRow,sg,arrow,len,comp,neg_dot,dot_neg,dot_diagonal,Category.assoc]

theorem on_generators (v : Maps B X X)
    (h : v _ _ path = -diagonal ((diagramOf B X).map α ≫ (diagramOf B X).map β ≫
      (diagramOf B X).map γ)) :
    readRows v _ _ path = -post (unitAt B X ⦋1⦌) (diagonal (𝟙 X)) := by
  rw [readRows,h,map_neg]
  apply congrArg Neg.neg
  funext m n
  by_cases e : m = n
  · subst n
    change gen B X ⦋0⦌ m ≫ diagonal _ m m = diagonal (𝟙 X) m m ≫ gen B X ⦋1⦌ m
    rw [diagonal_apply,diagonal_apply,HomologicalComplex.id_f,Category.id_comp,
      HomologicalComplex.comp_f,HomologicalComplex.comp_f,
      ← Category.assoc,gen_op,← Category.assoc,gen_op,gen_op]
  · simp [pre,post,diagonal,e]

open GLCAmitsurCupTest (C readOne readOne_unit)
open GLCAmitsurGaussian (coeff coeff_one)
open GLCAmitsurRoof (portion)
open GLCAmitsurProdTest (G t)
abbrev line := portion G

/-- Fold back only to observe the signed coordinate. -/
def sample (v : productPart C line line 3) : ℚ :=
  (t.inv ≫ readOne coeff (readRows v.val _ _ path) 0 0 ≫ t.hom).hom (1 : ℚ)

theorem read_signed (v : productPart C line line 3)
    (h : v.val _ _ path = -diagonal ((diagramOf C line).map α ≫ (diagramOf C line).map β ≫
      (diagramOf C line).map γ)) : sample v = -1 := by
  have u (w : Entries line (stage C line ⦋1⦌)) :
      readOne coeff (-w) = -readOne coeff w := by simp [readOne]
  rw [sample,on_generators C line v.val h,u,readOne_unit coeff coeff_one,
    Pi.neg_apply,Pi.neg_apply,diagonal_apply,HomologicalComplex.id_f]
  change (t.inv ≫ (-𝟙 (G.X 0)) ≫ t.hom).hom (1 : ℚ) = -1
  rw [Preadditive.neg_comp,Preadditive.comp_neg,Category.id_comp,t.inv_hom_id]
  rfl

theorem gaussian :
    sample (innerFirst C line 0 1) = -1 ∧ sample (outerFirst C line) = -1 ∧
    sample (innerFirst C line 1 0) = 0 := by
  refine ⟨read_signed _ (inner_word C line),read_signed _ (outer_word C line),?_⟩
  rw [sample,readRows,swap,map_zero,readOne,map_zero,map_zero]
  simp

theorem wrong_sign : sample (outerFirst C line) ≠ 1 := by
  rw [gaussian.2.1]
  norm_num

end
end GLCAmitsurWordDGTest
