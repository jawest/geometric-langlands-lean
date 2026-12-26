import GLCAmitsurLongLoop

/-! Restriction of Mathlib Hom cochains to the matrix coordinates
of the Amitsur strict complex. Only injectivity needs vanishing. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof GLCFoundations
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurDG
variable {A : Type u} [CommRing A]
variable {L M T U : ZCh A}

abbrev Mat (L T : ZCh A) (d : ℤ) := strictPart (portion L) (portion T) d

def matrix {d : ℤ} (x : Cochain L T d) : Mat L T d :=
  ⟨fun m n => if h : (m:ℤ) + d = n then x.v m n h else 0,
   fun _ _ h => dif_neg h⟩

theorem entry {d : ℤ} (x : Cochain L T d) (m n : ℕ) (h : (m:ℤ) + d = n) :
    (matrix x).val m n = x.v m n h := dif_pos h

theorem matrix_ext {d : ℤ} {x y : Mat L T d}
    (e : ∀ m n : ℕ, (m:ℤ) + d = n → x.val m n = y.val m n) : x = y := by
  apply Subtype.ext
  funext m n
  by_cases h : (m:ℤ) + d = n
  · exact e m n h
  · exact (x.property m n h).trans (y.property m n h).symm

def asMatrix (L T : ZCh A) (d : ℤ) : Cochain L T d →ₗ[A] Mat L T d where
  toFun := matrix
  map_add' x y := by
    apply matrix_ext
    intro m n h
    change (matrix (x+y)).val m n = (matrix x).val m n + (matrix y).val m n
    rw [entry _ m n h,entry _ m n h,entry _ m n h]
    rfl
  map_smul' a x := by
    apply matrix_ext
    intro m n h
    change (matrix (a • x)).val m n = a • (matrix x).val m n
    rw [entry _ m n h,entry _ m n h]
    rfl

def recover {d : ℤ} (x : Mat L T d) : ∀ p q : ℤ, L.X p ⟶ T.X q
  | .ofNat m, .ofNat n => x.val m n
  | _, _ => 0

theorem onto (L T : ZCh A) (d : ℤ) : Function.Surjective (asMatrix L T d) := by
  intro x
  refine ⟨Cochain.mk (fun p q _ => recover x p q), ?_⟩
  apply matrix_ext
  intro m n h
  exact entry (Cochain.mk (F := L) (G := T) (n := d) (fun p q _ => recover x p q)) m n h

theorem faithful (L T : ZCh A) [L.IsStrictlyGE 0] [T.IsStrictlyGE 0] (d : ℤ) :
    Function.Injective (asMatrix L T d) := by
  intro x y e
  change matrix x = matrix y at e
  apply Cochain.ext
  intro p q h
  cases p with
  | negSucc m => exact (L.isZero_of_isStrictlyGE 0 _ (by omega)).eq_of_src _ _
  | ofNat m =>
    cases q with
    | negSucc n => exact (T.isZero_of_isStrictlyGE 0 _ (by omega)).eq_of_tgt _ _
    | ofNat n =>
      exact (entry x m n h).symm.trans ((congrArg (fun z : Mat L T d => z.val m n) e).trans (entry y m n h))

end GLCAmitsurDG
