import GLCStraightStep
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}

/-- Strict compatibility means all the paths are constant, in the
sense of equality of simplicial maps over the whole parameter. -/
def Strict (a : P ⟶ space r) : Prop :=
  ∀ i, watch a i = fst _ ≫ leg a i

theorem strict_iff (a : P ⟶ space r) (A : P.Subcomplex) :
    Strict (A.ι ≫ a) ↔ ∀ i, Fixed A (watch a i) := by
  unfold Strict leg
  simp only [watch_pre]
  constructor
  · exact fun h i t x j => congrFun (NatTrans.congr_app (h i) t) (x,j)
  exact fun h i => NatTrans.ext (funext fun t => funext fun x => h i t x.1 x.2)

theorem Strict.compatible {a : P ⟶ space r} (h : Strict a) (i : ℕ) :
    leg a i = leg a (i+1) ≫ r i := by
  rw [← seam,h i]
  rfl

/-- Simultaneous straightening over an arbitrary parameter, with all
the old simplices kept fixed, including the tracks themselves. -/
theorem relative (hk : ∀ i, SSet.KanComplex (Z i))
    (hp : ∀ i, HomotopicalAlgebra.Fibration (r i)) (A : P.Subcomplex)
    (a : P ⟶ space r) (old : Strict (A.ι ≫ a)) :
    ∃ H : P ⊗ I ⟶ space r, endpoint _ 0 ≫ H = a ∧
      Strict (endpoint _ 1 ≫ H) ∧ Fixed A H := by
  obtain ⟨l,w,h⟩ := assemble A a hk hp ((strict_iff a A).mp old)
  have e (i) : endpoint _ 1 ≫ w i = (endpoint _ 0 ≫ w (i+1)) ≫ r i := by
    rw [(h i).2.1,(h (i+1)).1]
  let H := pack r w e
  have eq (i) : watch H i = w i := watch_pack _ _ _ _
  refine ⟨H,family_ext (fun i => ?_),fun i => ?_,?_⟩
  · rw [watch_pre,eq]
    exact (h i).2.2.1
  · rw [leg,watch_pre,eq,(h i).2.2.2.1]
    rfl
  have f : A.ι ▷ I ≫ H = fst _ ≫ A.ι ≫ a := by
    apply family_ext
    intro i
    rw [watch_pre,eq,watch_pre,old i]
    exact NatTrans.ext (funext fun t => funext fun x => (h i).2.2.2.2 t x.1.1 x.1.2 x.2)
  intro t x j
  exact (congrFun (NatTrans.congr_app f t) (x,j)).trans
    (congrFun (NatTrans.congr_app f t) (x,clock t 0)).symm

end GLCFoundations.Spaces.Straight
