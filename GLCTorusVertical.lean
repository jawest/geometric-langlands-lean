import GLCTorusHomotopy

/-! # Signed vertical retractions on arrays

The retractions and homotopies only live in the individual columns.
The factor (−1)^p in the homotopy cancels the vertical differential's sign.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
variable {k : Type u} [Field k]

variable {X Y : Double k} {f : X ⟶ Y}

structure Vertical (f : X ⟶ Y) where
  r : ∀ p, Y.X p ⟶ X.X p
  ri : ∀ p, f.f p ≫ r p = 𝟙 _
  h : ∀ p, Homotopy (𝟙 (Y.X p)) (r p ≫ f.f p)
  hi : ∀ p q, (f.f p).f (q+1) ≫ (h p).hom (q+1) q = 0

variable (s : Vertical f)

def verticalR : Grid Y →ₗ[k] Grid X where
  toFun x p q := ((s.r p).f q).hom (x p q)
  map_add' _ _ := by funext p q; simp
  map_smul' _ _ := by funext p q; simp

def verticalH : Grid Y →ₗ[k] Grid Y where
  toFun x p q := (-1 : k)^p • ((s.h p).hom (q+1) q).hom (x p (q+1))
  map_add' _ _ := by funext p q; simp [smul_add]
  map_smul' a x := by funext p q; simp [smul_comm a]

theorem verticalH_apply (x : Grid Y) (p q : ℕ) :
    verticalH s x p q = (-1 : k)^p • ((s.h p).hom (q+1) q).hom (x p (q+1)) := rfl

theorem signed_twice (k : Type u) [Field k]
    {N : Type u} [AddCommGroup N] [Module k N] (p : ℕ) (v : N) :
    (-1 : k)^p • (-1 : k)^p • v = v := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem vertical_deformation (x : Grid Y) :
    x = verticalH s (ver Y x) + ver Y (verticalH s x) + along f (verticalR s x) := by
  funext p q
  simp only [Pi.add_apply, verticalH_apply, ver_succ, map_smul, signed_twice]
  have e := (s.h p).comm q
  rw [Homotopy.dNext_cochainComplex] at e
  cases q with
  | zero =>
    rw [Homotopy.prevD_zero_cochainComplex, add_zero] at e
    rw [ver_zero, add_zero]
    exact congrArg (fun t => ModuleCat.Hom.hom t (x p 0)) e
  | succ q =>
    rw [Homotopy.prevD_succ_cochainComplex] at e
    rw [ver_succ, verticalH_apply, map_smul, signed_twice]
    exact congrArg (fun t => ModuleCat.Hom.hom t (x p (q+1))) e

def liftVertical : ColumnData f where
  r := verticalR s
  h := verticalH s
  ri x := by
    funext p q
    exact congrArg (fun t => ModuleCat.Hom.hom (HomologicalComplex.Hom.f t q) (x p q)) (s.ri p)
  hi x := by
    funext p q
    rw [verticalH_apply]
    have e : ((s.h p).hom (q+1) q).hom (along f x p (q+1)) = 0 :=
      congrArg (fun t => ModuleCat.Hom.hom t (x p (q+1))) (s.hi p q)
    rw [e, smul_zero]
    rfl
  deformation := vertical_deformation s
  on_r := by
    intro n x hx p q h
    change ((s.r p).f q).hom (x p q) = 0
    rw [hx p q h, map_zero]
  on_h := by
    intro n x hx p q h
    rw [verticalH_apply, hx p (q+1) (by omega), map_zero, smul_zero]
  drop := by
    intro n x hx p q h
    rw [verticalH_apply, hx p (q+1) (by omega), map_zero, smul_zero]

end
end GLCTorusTotal
