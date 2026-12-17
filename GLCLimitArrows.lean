import GLCLimitNatural
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)
open Simplicial SimplicialCategory Opposite
open Coherent (stepMap arrowAt apex leg)
open Ordinal (interval)
variable (D : naturals ⟶ ambient k) {i j l : ℕ}

theorem diagonal (i : ℕ) : arrowAt D (le_refl i) = 𝟙 _ := by
  have e : interval.{u+1} (le_refl i) = naturals.σ 0 (Coherent.node i) := by
    apply ULift.ext
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact Subsingleton.elim _ _
  have h : edge (arrowAt D (le_refl i)) = edge (𝟙 (Coherent.obj D i)) := by
    rw [← Coherent.image_eq,ConeRotation.identity_edge,Coherent.image,e]
    exact (congrFun (D.naturality (SimplexCategory.σ (0 : Fin 1)).op) (Coherent.node i)).trans
      (congrArg ((ambient k).σ 0) (Coherent.vertex_eq D i))
  exact edge_injective h

def faceIndex (a : i ≤ j) (b : j ≤ l) : naturals.{u} _⦋2⦌ :=
  ULift.up (ComposableArrows.mk₂ (homOfLE a) (homOfLE b))

theorem transitive (a : i ≤ j) (b : j ≤ l) :
    (Q).map (arrowAt D (a.trans b)) = (Q).map (arrowAt D a) ≫ (Q).map (arrowAt D b) := by
  have e : gen (arrowAt D (a.trans b)) = gen (arrowAt D a ≫ arrowAt D b) := by
    rw [gen_comp]
    apply gen_triangle _ _ _ (D.app _ (faceIndex a b))
    have face (r : Fin 3) {v w : ℕ} (h : v ≤ w)
        (d : naturals.δ r (faceIndex.{u+1} a b) = interval h) :
        (ambient k).δ r (D.app _ (faceIndex a b)) = edge (arrowAt D h) :=
      (congrFun (D.naturality (SimplexCategory.δ r).op) (faceIndex a b)).symm.trans
        ((congrArg (D.app _) d).trans (Coherent.image_eq D h))
    refine ⟨face 2 a ?_,face 0 b ?_,face 1 (a.trans b) ?_⟩
    all_goals
      apply ULift.ext
      refine ComposableArrows.ext₁ rfl rfl ?_
      exact Subsingleton.elim _ _
  rw [← Functor.map_comp]
  exact HomotopyCategory.eq_of_homotopy _ _ ((mappingGen_eq_iff k _ _).mp e).some

theorem actual (h : i ≤ j) :
    (Q).map (arrowAt D h) = (Q).map (link (stepMap D) h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [diagonal,show link (stepMap D) (le_refl i) = 𝟙 _ from Functor.OfSequence.map_id _ i]
  | succ j h ih =>
    rw [transitive D h (Nat.le_succ j),ih,← Functor.map_comp]
    exact congrArg (Q).map ((Functor.OfSequence.map_comp (stepMap D) i j (j+1) h (Nat.le_succ j)).trans
      (congrArg (fun g => link (stepMap D) h ≫ g)
        (Functor.OfSequence.map_le_succ (stepMap D) j))).symm

end GLCFoundations.FieldStages.Weights.Telescope.Compact
