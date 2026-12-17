import GLCSpectralCellLift

/-!
# From null-homotopies against acyclic targets to K-projectivity

The cone detects lifts, and the cone translated by −1 detects reflection
of homotopies. Both signs come from the actual translation functor.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

theorem shifted_acyclic (n : ℤ) (h : acyclic X.M) : acyclic (translated n X).M := by
  intro j x hx hd
  have e : X.M.diff x = 0 := by
    change sign k n • X.M.diff x = 0 at hd
    rw [← sign_twice (k := k) n (X.M.diff x), hd, smul_zero]
  obtain ⟨t,ht,dt⟩ := h (j+n) x hx e
  refine ⟨sign k n • t, ?_, ?_⟩
  · change _ ∈ X.M.gr (j-1+n)
    rw [show j-1+n = j+n-1 by omega]
    exact Submodule.smul_mem _ _ ht
  · change sign k n • X.M.diff (sign k n • t) = x
    rwa [map_smul,sign_twice]

theorem null_lifts (h : nullTest Z) : lifts Z := by
  intro A B w hw f
  obtain ⟨t⟩ := h (B := dgCone w) (cone_acyclic w hw) (f ≫ coneLeg w)
  have ha (x : Z.V) : t.h (Z.M.act x) = (-B.M.act (t.h x).1, A.M.act (t.h x).2) := by
    rw [t.act]
    change (-B.M.act (t.h x).1, - -A.M.act (t.h x).2) = _
    rw [neg_neg]
  have hd (x : Z.V) : (B.M.diff (t.h x).1 + w.val (t.h x).2 + (t.h (Z.M.diff x)).1,
      -A.M.diff (t.h x).2 + (t.h (Z.M.diff x)).2) = (f.val x,0) := t.eqn x
  let g : Z ⟶ A := ⟨(LinearMap.snd k _ _).comp t.h, by
    refine ⟨fun j x hx => ?_, fun x => congrArg Prod.snd (ha x), fun x => ?_⟩
    · have ht : (t.h x).2 ∈ A.M.gr (j-1+1) := (t.degree j x hx).2
      simpa using ht
    · exact (neg_add_eq_zero.mp (congrArg Prod.snd (hd x))).symm⟩
  refine ⟨g, (LinearMap.fst k _ _).comp t.h, fun j x hx => (t.degree j x hx).1,
    fun x => congrArg Prod.fst (ha x), fun x => ?_⟩
  change B.M.diff (t.h x).1 + (t.h (Z.M.diff x)).1 = f.val x - w.val (t.h x).2
  apply eq_sub_iff_add_eq.mpr
  rw [add_right_comm]
  exact congrArg Prod.fst (hd x)

theorem null_source (h : nullTest Z) : KSource Z := by
  refine ⟨null_lifts h, ?_⟩
  intro A B w hw f g e
  obtain ⟨s,sd,sa,se⟩ := e
  let C := translated (-1) (dgCone w)
  have eqD (y : C.V) : C.M.diff y = (-(B.M.diff y.1 + w.val y.2), A.M.diff y.2) := by
    change sign k (-1) • (B.M.diff y.1 + w.val y.2, -A.M.diff y.2) = _
    simp [sign]
  have eqA (y : C.V) : C.M.act y = (-B.M.act y.1, A.M.act y.2) := by
    change sign k (-1) • (B.M.act y.1, -A.M.act y.2) = _
    simp [sign]
  let F : Z ⟶ C := ⟨(-s).prod (f.val - g.val), by
    refine ⟨fun j x hx => ⟨Submodule.neg_mem _ (sd _ _ hx),?_⟩, ?_, ?_⟩
    · change f.val x - g.val x ∈ A.M.gr (j+ -1+1)
      rw [show j+ -1+1 = j by omega]
      exact Submodule.sub_mem _ (f.property.1 _ _ hx) (g.property.1 _ _ hx)
    · intro x
      rw [eqA]
      change (-s (Z.M.act x), f.val (Z.M.act x) - g.val (Z.M.act x)) =
        (-B.M.act (-(s x)), A.M.act (f.val x - g.val x))
      rw [sa, map_neg, map_sub, f.property.2.1, g.property.2.1]
    · intro x
      rw [eqD]
      have he : B.M.diff (s x) + s (Z.M.diff x) = w.val (f.val x) - w.val (g.val x) := se x
      apply Prod.ext
      · change -s (Z.M.diff x) = -(B.M.diff (-(s x)) + w.val (f.val x - g.val x))
        rw [map_neg, map_sub, ← he, neg_add_cancel_left]
      · change f.val (Z.M.diff x) - g.val (Z.M.diff x) = A.M.diff (f.val x - g.val x)
        rw [map_sub, f.property.2.2, g.property.2.2]⟩
  obtain ⟨t⟩ := h (B := C) (shifted_acyclic (X := dgCone w) (-1) (cone_acyclic w hw)) F
  refine ⟨(LinearMap.snd k _ _).comp t.h, ?_, ?_, ?_⟩
  · intro j x hx
    have ht : (t.h x).2 ∈ A.M.gr (j-1+ -1+1) := (t.degree j x hx).2
    rwa [show j-1+ -1+1 = j-1 by omega] at ht
  · intro x
    have e := t.act x
    rw [eqA] at e
    exact congrArg Prod.snd e
  · intro x
    have e := t.eqn x
    rw [eqD] at e
    exact congrArg Prod.snd e

end
end GLCSpectral
