import GLCApexNetPlan
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {x : Local d} {i j k : Window K}

abbrev flag (e : i ≤ j) (g : j ≤ k) : Index K _⦋2⦌ :=
  ComposableArrows.mk₂ (homOfLE e) (homOfLE g)

variable (a : Plan x (𝟙 (Index K)))

def edge (e : i ≤ j) : U d i _⦋1⦌ :=
  a.val (ComposableArrows.mk₁ (homOfLE e)) i le_rfl

def triangle (e : i ≤ j) (g : j ≤ k) : U d i _⦋2⦌ := a.val (flag e g) i le_rfl

theorem ends (e : i ≤ j) :
    (U d i).δ 1 (edge a e) = x.atW i ∧
    (U d i).δ 0 (edge a e) = (cut d e).app _ (x.atW j) := by
  constructor
  · exact (a.nat (SimplexCategory.δ 1).op (ComposableArrows.mk₁ (homOfLE e)) i le_rfl).symm.trans
      (a.base _ _ _)
  exact (a.nat (SimplexCategory.δ 0).op (ComposableArrows.mk₁ (homOfLE e)) i le_rfl).symm.trans
    (a.base _ _ _)

theorem face (z : Index K _⦋2⦌) (e : i ≤ first (𝟙 _) z)
    (r : Fin 3) (g : i ≤ j)
    (q : (Index K).δ r z = ComposableArrows.mk₁ (homOfLE g)) :
    (U d i).δ r (a.val z i e) = edge a g := by
  have b (y : Index K _⦋1⦌) (l : i ≤ first (𝟙 _) y)
      (s : y = ComposableArrows.mk₁ (homOfLE g)) : a.val y i l = edge a g := by
    subst y; rfl
  exact (a.nat (SimplexCategory.δ r).op z i e).symm.trans (b _ _ q)

/-- The zeroth face is restriction of the later comparison, while
the other two faces use the chosen long and short comparisons. -/
theorem faces (e : i ≤ j) (g : j ≤ k) :
    (U d i).δ 0 (triangle a e g) = (cut d e).app _ (edge a g) ∧
    (U d i).δ 1 (triangle a e g) = edge a (e.trans g) ∧
    (U d i).δ 2 (triangle a e g) = edge a e := by
  refine ⟨?_,face a (flag e g) le_rfl 1 _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)),
    face a (flag e g) le_rfl 2 _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))⟩
  have b (y : Index K _⦋1⦌) (l : i ≤ first (𝟙 _) y)
      (s : y = ComposableArrows.mk₁ (homOfLE g)) :
      a.val y i l = (cut d e).app _ (edge a g) := by
    subst y; exact (a.lower _ e le_rfl).symm
  exact (a.nat (SimplexCategory.δ 0).op (flag e g) i le_rfl).symm.trans
    (b _ _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))

end GLCFoundations.ApexNet
