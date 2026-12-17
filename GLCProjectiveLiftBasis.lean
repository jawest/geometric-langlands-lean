import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Nakayama

/-! Lifting a specified reduced basis over a square-zero quotient.
No finite generation is needed. The reduced generator must be a basis on
the special fibre, since a cyclic quotient need not be free of rank one. -/

namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true

variable {A : Type u} {R : Type v} {M : Type w} [CommRing A] [CommRing R]
  [AddCommGroup M] [Module A M]

structure Thickening (A : Type u) (R : Type v) [CommRing A] [CommRing R] where
  π : A →+* R
  onto : Function.Surjective π
  square : ∀ a b, π a = 0 → π b = 0 → a * b = 0

/-- A reduced coordinate on M. Its kernel condition identifies its domain
after reduction with the actual quotient by I M, for I = ker π. -/
structure Reduction (p : Thickening A R) (M : Type w) [AddCommGroup M] [Module A M] where
  read : M →+ R
  onto : Function.Surjective read
  scale : ∀ a m, read (a • m) = p.π a * read m
  ker : ∀ m, read m = 0 ↔ m ∈ RingHom.ker p.π • (⊤ : Submodule A M)

variable {p : Thickening A R}

/-- Accept a basis in quotient coordinates, without a lifted generator. -/
def fromQuotient (p : Thickening A R)
    (e : (M ⧸ (RingHom.ker p.π • (⊤ : Submodule A M))) ≃+ R)
    (h : ∀ a x, e (a • x) = p.π a * e x) : Reduction p M where
  read := e.toAddMonoidHom.comp
    (RingHom.ker p.π • (⊤ : Submodule A M)).mkQ.toAddMonoidHom
  onto := e.surjective.comp (Submodule.mkQ_surjective _)
  scale a m := h a (Submodule.Quotient.mk m)
  ker _ := (map_eq_zero_iff e e.injective).trans (Submodule.Quotient.mk_eq_zero _)

def nearOne (p : Thickening A R) (a : A) (ha : p.π a = 1) : Aˣ where
  val := a
  inv := 1 - (a - 1)
  val_inv := by
    have h := p.square (a - 1) (a - 1) (by rw [map_sub, ha, map_one, sub_self])
      (by rw [map_sub, ha, map_one, sub_self])
    linear_combination -h
  inv_val := by
    have h := p.square (a - 1) (a - 1) (by rw [map_sub, ha, map_one, sub_self])
      (by rw [map_sub, ha, map_one, sub_self])
    linear_combination -h

variable (q : Reduction p M)

abbrev Lift := {m : M // q.read m = 1}

def pick : Lift q := ⟨(q.onto 1).choose, (q.onto 1).choose_spec⟩

theorem annihilate (a : A) (ha : p.π a = 0) (x : M) (hx : q.read x = 0) : a • x = 0 := by
  refine Submodule.smul_induction_on ((q.ker x).mp hx) ?_ ?_
  · intro b hb m _
    rw [← mul_smul, p.square a b ha (RingHom.mem_ker.mp hb), zero_smul]
  · intro x y h g
    rw [smul_add, h, g, add_zero]

theorem residual (m : Lift q) (x : M) : ∃ a : A, q.read (x - a • m.val) = 0 := by
  obtain ⟨a,ha⟩ := p.onto (q.read x)
  exact ⟨a, by rw [map_sub, q.scale, m.property, mul_one, ha, sub_self]⟩

/-- Correct the first lift using I² = 0. -/
theorem spans (m : Lift q) : Function.Surjective (LinearMap.toSpanSingleton A M m.val) := by
  have aux (x : M) (hx : q.read x = 0) : ∃ a : A, a • m.val = x := by
    refine Submodule.smul_induction_on ((q.ker x).mp hx) ?_ ?_
    · intro b hb y _
      obtain ⟨c,hc⟩ := residual q m y
      have t := annihilate q b (RingHom.mem_ker.mp hb) _ hc
      rw [smul_sub, ← mul_smul, sub_eq_zero] at t
      exact ⟨b*c,t.symm⟩
    · rintro x y ⟨b,rfl⟩ ⟨c,rfl⟩
      exact ⟨b+c, add_smul _ _ _⟩
  intro x
  obtain ⟨a,ha⟩ := residual q m x
  obtain ⟨b,hb⟩ := aux _ ha
  exact ⟨b+a, by rw [LinearMap.toSpanSingleton_apply, add_smul, hb, sub_add_cancel]⟩

variable [Module.Projective A M]

theorem independent (m : Lift q) : Function.Injective (LinearMap.toSpanSingleton A M m.val) := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property _ LinearMap.id (spans q m)
  have h : s m.val • m.val = m.val := LinearMap.congr_fun hs m.val
  have e := congrArg q.read h
  rw [q.scale, m.property, mul_one] at e
  intro a b hab
  have t := congrArg s hab
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at t
  exact (nearOne p _ e).isUnit.mul_right_cancel t

def trivialize (m : Lift q) : A ≃ₗ[A] M :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M m.val) ⟨independent q m, spans q m⟩

theorem trivialize_apply (m : Lift q) (a : A) : trivialize q m a = a • m.val := rfl

def singleBasis (m : Lift q) : Basis Unit A M :=
  (Basis.singleton Unit A).map (trivialize q m)

theorem singleBasis_apply (m : Lift q) : singleBasis q m () = m.val := by
  rw [singleBasis, Basis.map_apply, Basis.singleton_apply, trivialize_apply, one_smul]

theorem coord_read (m : Lift q) (x : M) : p.π ((trivialize q m).symm x) = q.read x := by
  have h := congrArg q.read ((trivialize q m).apply_symm_apply x)
  rwa [trivialize_apply, q.scale, m.property, mul_one] at h

end
end GLC1.ProjectiveLine.InfLine
