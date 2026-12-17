import GLCProjectiveLiftBasis
import GLCProjectiveInfDual

/-! The choices form a torsor under the kernel of reduction on units.
For a dual number ring the same parameter is the coefficient of ε in InfLine.step. -/

namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true

variable {A : Type u} {R : Type v} {M : Type w} [CommRing A] [CommRing R]
  [AddCommGroup M] [Module A M]

abbrev UnitsOne (p : Thickening A R) := {u : Aˣ // p.π u.val = 1}

def onePlus (p : Thickening A R) : RingHom.ker p.π ≃ UnitsOne p where
  toFun x := by
    have h : p.π (1 + x.val) = 1 := by rw [map_add, map_one, RingHom.mem_ker.mp x.property, add_zero]
    exact ⟨nearOne p _ h, h⟩
  invFun u := ⟨u.val.val - 1, RingHom.mem_ker.mpr (by rw [map_sub, u.property, map_one, sub_self])⟩
  left_inv x := Subtype.ext (add_sub_cancel_left 1 x.val)
  right_inv u := Subtype.ext (Units.ext (show 1 + (u.val.val - 1) = u.val.val by rw [add_comm, sub_add_cancel]))

theorem onePlus_apply (p : Thickening A R) (x : RingHom.ker p.π) :
    (onePlus p x).val.val = 1 + x.val := rfl

theorem onePlus_add (p : Thickening A R) (x y : RingHom.ker p.π) :
    (onePlus p (x+y)).val = (onePlus p x).val * (onePlus p y).val := by
  apply Units.ext
  change 1 + (x.val + y.val) = (1 + x.val)*(1 + y.val)
  rw [add_mul, one_mul, mul_add, mul_one,
    p.square _ _ (RingHom.mem_ker.mp x.property) (RingHom.mem_ker.mp y.property), add_zero,
    add_assoc, add_comm x.val]

def regular (p : Thickening A R) : Reduction p A where
  read := p.π.toAddMonoidHom
  onto := p.onto
  scale a b := map_mul p.π a b
  ker a := by
    constructor
    · intro h
      have t := Submodule.smul_mem_smul (RingHom.mem_ker.mpr (show p.π a = 0 from h))
        (show (1 : A) ∈ (⊤ : Submodule A A) from Submodule.mem_top)
      rw [smul_eq_mul a (1 : A), mul_one] at t
      exact t
    · intro h
      refine Submodule.smul_induction_on h ?_ ?_
      · intro b hb x _
        change p.π (b*x) = 0
        rw [map_mul, RingHom.mem_ker.mp hb, zero_mul]
      · intro x y hx hy
        rw [map_add, hx, hy, add_zero]

variable {p : Thickening A R} (q : Reduction p M)

def move (u : UnitsOne p) (x : Lift q) : Lift q :=
  ⟨u.val.val • x.val, by rw [q.scale, u.property, x.property, one_mul]⟩

variable [Module.Projective A M]

/-- The old basis x is ratio x y times the new basis y, so the
coordinates of a section transform by ratio x y from x to y. -/
def ratio (x y : Lift q) : UnitsOne p :=
  let h := (coord_read q y x.val).trans x.property
  ⟨nearOne p _ h, h⟩

theorem transport (x y : Lift q) : (ratio q x y).val.val • y.val = x.val :=
  (trivialize q y).apply_symm_apply _

theorem ratio_unique (x y : Lift q) (u : A) (h : u • y.val = x.val) :
    u = (ratio q x y).val.val := (trivialize q y).injective (h.trans (transport q x y).symm)

def choices (y : Lift q) : UnitsOne p ≃ Lift q where
  toFun u := move q u y
  invFun x := ratio q x y
  left_inv u := Subtype.ext (Units.ext (ratio_unique q (move q u y) y u.val.val rfl).symm)
  right_inv x := Subtype.ext (transport q x y)

theorem ratio_id (x : Lift q) : (ratio q x x).val = 1 :=
  Units.ext (ratio_unique q x x 1 (one_smul _ _)).symm

theorem ratio_comp (x y z : Lift q) :
    (ratio q x z).val = (ratio q y z).val * (ratio q x y).val := by
  apply Units.ext
  symm
  apply ratio_unique
  rw [Units.val_mul, mul_comm, mul_smul, transport, transport]

def thick (R : Type v) [CommRing R] : Thickening (DualNumber R) R where
  π := (TrivSqZeroExt.fstHom R R R).toRingHom
  onto x := ⟨(x,0),rfl⟩
  square a b ha hb := by
    rw [← tiny_all a ha, ← tiny_all b hb, tiny_mul]

def stepEquiv (R : Type v) [CommRing R] : R ≃ UnitsOne (thick R) where
  toFun a := ⟨step a,rfl⟩
  invFun t := t.val.val.snd
  left_inv _ := rfl
  right_inv t := Subtype.ext (step_all t.val t.property)

def generators {N : Type w} [AddCommGroup N] [Module (DualNumber R) N]
    [Module.Projective (DualNumber R) N] (d : Reduction (thick R) N) (y : Lift d) :
    R ≃ Lift d := (stepEquiv R).trans (choices d y)

end
end GLC1.ProjectiveLine.InfLine
