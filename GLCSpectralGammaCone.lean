import GLCSpectralTelFinal

/-! # Signed cone fibers, their projection and the acyclic-target criterion -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

variable {U : Type u} [AddCommGroup U] [Module k U]
variable {A : Data k V} {B : Data k W} {C : Data k U}

theorem morph_ext {f g : Morph A B} (h : ∀ x, f.f x = g.f x) : f = g := by
  have e := LinearMap.ext h
  cases f; cases g
  cases e
  rfl

def ident (A : Data k V) : Morph A A where
  f := LinearMap.id
  degree _ _ h := h
  chain _ := rfl
  linear _ := rfl

def thenMap (f : Morph A B) (g : Morph B C) : Morph A C where
  f := g.f.comp f.f
  degree j x hx := g.degree j _ (f.degree j x hx)
  chain x := by simp only [LinearMap.comp_apply,f.chain,g.chain]
  linear x := by simp only [LinearMap.comp_apply,f.linear,g.linear]

variable (f : Morph A B)
abbrev fiber := desuspend (cone f)

theorem fiber_grade (y : W) (x : V) :
    (y,x) ∈ (fiber f).gr i ↔ y ∈ B.gr (i-1) ∧ x ∈ A.gr i := by
  change y ∈ B.gr (i-1) ∧ x ∈ A.gr (i-1+1) ↔ _
  rw [sub_add_cancel]

theorem fiber_d (y : W) (x : V) :
    (fiber f).δ (y,x) = (-(B.δ y + f.f x),A.δ x) := by
  change (-(B.δ y + f.f x),- -A.δ x) = _
  rw [neg_neg]

theorem fiber_closed (y : W) (x : V) (hc : (fiber f).δ (y,x) = 0) :
    B.δ y + f.f x = 0 ∧ A.δ x = 0 := by
  rw [fiber_d] at hc
  exact ⟨neg_eq_zero.mp (congrArg Prod.fst hc),congrArg Prod.snd hc⟩

def forgetFiber : Morph (fiber f) A where
  f := LinearMap.snd k _ _
  degree _ _ h := ((fiber_grade _ _ _).mp h).2
  chain x := congrArg Prod.snd (fiber_d f x.1 x.2)
  linear _ := rfl

def enterFiber : Morph (desuspend B) (fiber f) where
  f := LinearMap.id.prod 0
  degree _ _ h := (fiber_grade _ _ _).mpr ⟨h,Submodule.zero_mem _⟩
  chain y := by
    change (-B.δ y,0) = (fiber f).δ (y,0)
    rw [fiber_d,map_zero,add_zero,map_zero]
  linear x := Prod.ext rfl (map_zero A.T).symm

/-- The canonical degree −1 homotopy of the composite to B sends (y,x) to −y. -/
theorem fiber_null (y : W) (x : V) :
    B.δ (-y) + -((fiber f).δ (y,x)).1 = f.f ((forgetFiber f).f (y,x)) := by
  rw [fiber_d,map_neg]
  change -B.δ y + - -(B.δ y + f.f x) = f.f x
  rw [neg_neg,neg_add_cancel_left]

def Boundaries (B : Data k W) : Prop :=
  ∀ j, ∀ y ∈ B.gr j, B.δ y = 0 → ∃ z ∈ B.gr (j-1), B.δ z = y

theorem forget_qis (hb : Boundaries B) : QuasiIso (induced (forgetFiber f)) := by
  apply strict_qis
  · intro j x hx dx
    obtain ⟨a,ha,da⟩ := hb j _ (f.degree _ _ hx) (by rw [← f.chain,dx,map_zero])
    refine ⟨(-a,x),(fiber_grade _ _ _).mpr ⟨Submodule.neg_mem _ ha,hx⟩,?_,
      0,Submodule.zero_mem _,?_⟩
    · rw [fiber_d,map_neg,da,neg_add_cancel,neg_zero,dx]; rfl
    · rw [map_zero,zero_add]; rfl
  · rintro j ⟨y,x⟩ h hc ⟨a,ha,da⟩
    change A.δ a = x at da
    have hy := ((fiber_grade _ _ _).mp h).1
    obtain ⟨z,hz,dz⟩ := hb (j-1) (y + f.f a) (Submodule.add_mem _ hy (f.degree _ _ ha))
      (by rw [map_add,← f.chain,da]; exact (fiber_closed f y x hc).1)
    refine ⟨(-z,a),(fiber_grade _ _ _).mpr ⟨Submodule.neg_mem _ hz,ha⟩,?_⟩
    rw [fiber_d,map_neg,dz,da,neg_add_rev,neg_neg,add_comm y,neg_add_cancel_left]

end
end GLCSpectral.Koszul.Telescope
