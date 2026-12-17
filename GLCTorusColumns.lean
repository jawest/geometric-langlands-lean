import GLCTorusProjector
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # First-quadrant cochains

Use arrays indexed by horizontal arity and vertical degree. The total
complex below takes just one finite diagonal in each degree. The sign
on the vertical differential is (−1) to the horizontal degree.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
variable {k : Type u} [Field k]

abbrev Col (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℕ
abbrev Double (k : Type u) [Field k] := CochainComplex (Col k) ℕ
abbrev Cell (X : Double k) (p q : ℕ) := ↥((X.X p).X q)
abbrev Grid (X : Double k) := ∀ p q, Cell X p q

def hor (X : Double k) : Grid X →ₗ[k] Grid X where
  toFun x := fun
    | 0, _ => 0
    | p+1, q => ((X.d p (p+1)).f q).hom (x p q)
  map_add' x y := by funext p q; cases p <;> simp
  map_smul' a x := by funext p q; cases p <;> simp

def ver (X : Double k) : Grid X →ₗ[k] Grid X where
  toFun x p := fun
    | 0 => 0
    | q+1 => (-1 : k)^p • ((X.X p).d q (q+1)).hom (x p q)
  map_add' x y := by funext p q; cases q <;> simp [smul_add]
  map_smul' a x := by funext p q; cases q <;> simp [smul_comm a]

def D (X : Double k) := hor X + ver X

variable {X Y Z : Double k}

theorem hor_zero (x : Grid X) (q : ℕ) : hor X x 0 q = 0 := rfl
theorem hor_succ (x : Grid X) (p q : ℕ) :
    hor X x (p+1) q = ((X.d p (p+1)).f q).hom (x p q) := rfl
theorem ver_zero (x : Grid X) (p : ℕ) : ver X x p 0 = 0 := rfl
theorem ver_succ (x : Grid X) (p q : ℕ) :
    ver X x p (q+1) = (-1 : k)^p • ((X.X p).d q (q+1)).hom (x p q) := rfl

theorem hor_sq (x : Grid X) : hor X (hor X x) = 0 := by
  funext p q
  rcases p with _|(_|p)
  · rfl
  · rw [hor_succ, hor_zero, map_zero]; rfl
  · exact congrArg (fun t => ModuleCat.Hom.hom (HomologicalComplex.Hom.f t q) (x p q))
      (X.d_comp_d p (p+1) (p+2))

theorem ver_sq (x : Grid X) : ver X (ver X x) = 0 := by
  funext p q
  rcases q with _|(_|q)
  · rfl
  · rw [ver_succ, ver_zero, map_zero, smul_zero]; rfl
  · rw [ver_succ, ver_succ, map_smul]
    have e : ((X.X p).d (q+1) (q+2)).hom (((X.X p).d q (q+1)).hom (x p q)) = 0 :=
      congrArg (fun t => ModuleCat.Hom.hom t (x p q)) ((X.X p).d_comp_d q (q+1) (q+2))
    rw [e, smul_zero, smul_zero]
    rfl

theorem anti (x : Grid X) : hor X (ver X x) + ver X (hor X x) = 0 := by
  funext p q
  simp only [Pi.add_apply, Pi.zero_apply]
  cases p with
  | zero => cases q <;> simp only [hor_zero, ver_zero, ver_succ, map_zero, smul_zero, add_zero]
  | succ p =>
    cases q with
    | zero => rw [ver_zero, hor_succ, ver_zero, map_zero, add_zero]
    | succ q =>
      have e : ((X.X (p+1)).d q (q+1)).hom (((X.d p (p+1)).f q).hom (x p q)) =
          ((X.d p (p+1)).f (q+1)).hom (((X.X p).d q (q+1)).hom (x p q)) :=
        congrArg (fun t => ModuleCat.Hom.hom t (x p q)) ((X.d p (p+1)).comm q (q+1))
      rw [hor_succ, ver_succ, ver_succ, hor_succ, e, map_smul, pow_succ,
        mul_neg_one, neg_smul, add_neg_cancel]

theorem D_sq (x : Grid X) : D X (D X x) = 0 := by
  rw [D, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, hor_sq, ver_sq,
    zero_add, add_zero, anti]

def along (f : X ⟶ Y) : Grid X →ₗ[k] Grid Y where
  toFun x p q := ((f.f p).f q).hom (x p q)
  map_add' _ _ := by funext p q; simp
  map_smul' _ _ := by funext p q; simp

theorem along_apply (f : X ⟶ Y) (x : Grid X) (p q : ℕ) :
    along f x p q = ((f.f p).f q).hom (x p q) := rfl

theorem along_D (f : X ⟶ Y) (x : Grid X) : D Y (along f x) = along f (D X x) := by
  rw [D, D, LinearMap.add_apply, LinearMap.add_apply, map_add]
  congr 1
  · funext p q
    cases p with
    | zero => rw [along_apply, hor_zero, hor_zero, map_zero]
    | succ p =>
      exact congrArg (fun t => ModuleCat.Hom.hom (HomologicalComplex.Hom.f t q) (x p q))
        (f.comm p (p+1))
  · funext p q
    cases q with
    | zero => rw [along_apply, ver_zero, ver_zero, map_zero]
    | succ q =>
      rw [ver_succ, along_apply, along_apply, ver_succ, map_smul]
      exact congrArg (fun t => (-1 : k)^p • ModuleCat.Hom.hom t (x p q))
        ((f.f p).comm q (q+1))

end
end GLCTorusTotal
