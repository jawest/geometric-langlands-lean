import GLCCosimplicialLimitHomology
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The coefficient row given by functions on the simplex represented by a fixed vertex object. -/
open CategoryTheory CategoryTheory.Limits Simplicial
namespace GLCSimplexCofreeCochains
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

/-- Add an initial vertex zero to a monotone simplex. -/
def prependZero {p : ℕ} {Δ : SimplexCategory} (a : ⦋p⦌ ⟶ Δ) : ⦋p+1⦌ ⟶ Δ :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 a.toOrderHom, by
    intro i j h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      exact Fin.zero_le _
    · refine Fin.cases ?_ (fun j h => ?_) j
      · intro h
        change i.val + 1 ≤ 0 at h
        omega
      · exact a.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)⟩

theorem prepend_face_zero {p : ℕ} {Δ : SimplexCategory} (a : ⦋p⦌ ⟶ Δ) :
    SimplexCategory.δ (n := p) 0 ≫ prependZero a = a := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  change Fin.cases 0 a.toOrderHom ((0 : Fin (p+2)).succAbove j) = a.toOrderHom j
  rw [Fin.zero_succAbove]
  rfl

theorem prepend_face_succ {p : ℕ} {Δ : SimplexCategory} (a : ⦋p+1⦌ ⟶ Δ)
    (i : Fin (p+2)) :
    SimplexCategory.δ (n := p+1) i.succ ≫ prependZero a =
      prependZero (SimplexCategory.δ (n := p) i ≫ a) := by
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · change Fin.cases (motive := fun _ => Fin (Δ.len + 1)) 0
      (fun j => a.toOrderHom j) (i.succ.succAbove 0) = (0 : Fin (Δ.len + 1))
    rw [Fin.succ_succAbove_zero]
    rfl
  · change Fin.cases 0 a.toOrderHom (i.succ.succAbove j.succ) = a.toOrderHom (i.succAbove j)
    rw [Fin.succ_succAbove_succ]
    rfl

variable {A : Type u} [CommRing A] (Δ : SimplexCategory) (M : ModuleCat.{u} A)

/-- Functions from simplices into the coefficient module, contravariant in
the simplex set and therefore covariant in the indexing simplex. -/
def cofree : CosimplicialObject (ModuleCat.{u} A) where
  obj Θ := ModuleCat.of A ((Θ ⟶ Δ) → M)
  map f := ModuleCat.ofHom
    { toFun := fun g a => g (f ≫ a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id Θ := by
    apply ModuleCat.hom_ext
    ext g a
    change g (𝟙 Θ ≫ a) = g a
    rw [Category.id_comp]
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext x a
    change x ((f ≫ g) ≫ a) = x (f ≫ (g ≫ a))
    rw [Category.assoc]

/-- The cochain contraction evaluates on the simplex with an extra initial vertex. -/
def lower (p : ℕ) : (cofree Δ M).obj ⦋p+1⦌ ⟶ (cofree Δ M).obj ⦋p⦌ :=
  ModuleCat.ofHom
    { toFun := fun g a => g (prependZero a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end
end GLCSimplexCofreeCochains
