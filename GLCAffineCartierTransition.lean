import GLCAffineCartierAction

/-!
# Inversion transitions and horizontal kernels

Both charts have their own polynomial variable. A transition on the
overlap is additive and semilinear for the inversion automorphism.
-/

open CategoryTheory Polynomial GLCAffineOperator TensorProduct GLCAffineTaylor
namespace GLCAffineCartier.Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {p : ℕ}
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "σ" => inversion k
local notation "A₀" => ObjectProperty.FullSubcategory (downstairs k)
local notation "A₁" => ObjectProperty.FullSubcategory (upstairs k p)

structure Change (M N : A₀) where
  hom : M.obj →+ N.obj
  scalar : ∀ a : k[X], ∀ x, hom (a • x) = act N.property (σ (j a)) (hom x)

structure DifferentialChange (P Q : A₁) where
  hom : P.obj.carrier →+ Q.obj.carrier
  scalar : ∀ a : k[X], ∀ x, hom (a • x) = act Q.property (σ (j a)) (hom x)
  chain : ∀ x, hom (P.obj.conn.op x) = -(X : k[X]) ^ 2 • Q.obj.conn.op (hom x)

theorem change_laurent {M N : A₀} (f : Change M N) (b : B) (x : M.obj) :
    f.hom (act M.property b x) = act N.property (σ b) (f.hom x) :=
  move_scalar M.property N.property (σ) f.hom f.scalar b x

theorem differentialChange_laurent {P Q : A₁} (f : DifferentialChange P Q)
    (b : B) (x : P.obj.carrier) :
    f.hom (act P.property b x) = act Q.property (σ b) (f.hom x) :=
  move_scalar P.property Q.property (σ) f.hom f.scalar b x

theorem change_horizontal {P Q : A₁} (f : DifferentialChange P Q)
    {x : P.obj.carrier} (hx : P.obj.conn.op x = 0) : Q.obj.conn.op (f.hom x) = 0 := by
  have h := f.chain x
  rw [hx, map_zero, neg_smul, eq_neg_iff_add_eq_zero, zero_add] at h
  exact ((localized_iff k Q.obj.carrier (by decide : 2 ≠ 0)).mp Q.property).1
    (h.trans (smul_zero _).symm)

variable [CharP k p] [NeZero p]
local notation "E₀" => equivalence k p
local notation "F" => CategoryTheory.Equivalence.functor (onOpen k p)
local notation "H" => CategoryTheory.Equivalence.inverse (onOpen k p)
local notation "φ" => substitute k p

/-- Inclusion of the actual kernel, with its downstairs module structure. -/
def inclusion (P : A₁) : ((H).obj P).obj →+ P.obj.carrier :=
  (invariant P.obj).subtype.toAddMonoidHom

theorem inclusion_scalar (P : A₁) (b : B) (x : ((H).obj P).obj) :
    inclusion P (act ((H).obj P).property b x) = act P.property (φ b) (inclusion P x) := by
  apply move_scalar _ _ _ _ _ b x
  intro a m
  rw [substitute_polynomial, act_polynomial]
  rfl

/-- Restrict a transition satisfying the chain rule to the horizontal kernels. -/
def horizontalChange {P Q : A₁} (f : DifferentialChange P Q) :
    Change ((H).obj P) ((H).obj Q) where
  hom := {
    toFun := fun x => (show invariant Q.obj from
      ⟨f.hom (inclusion P x), change_horizontal f (show P.obj.conn.op (inclusion P x) = 0 from
        (show invariant P.obj from x).property)⟩)
    map_zero' := Subtype.ext (map_zero f.hom)
    map_add' := fun x y => Subtype.ext (map_add f.hom (inclusion P x) (inclusion P y)) }
  scalar := by
    intro a x
    apply (show Function.Injective (inclusion Q) from Subtype.val_injective)
    rw [inclusion_scalar, ← inversion_substitute, substitute_polynomial]
    exact f.scalar (expand k p a) (inclusion P x)

variable (p)

/-- The restricted unit, followed by inclusion in the tensor product. -/
def unitValue (M : A₀) : M.obj →+ ((F).obj M).obj.carrier :=
  (inclusion ((F).obj M)).comp ((downstairs k).ι.map
    ((onOpen k p).unit.app M)).hom.toAddMonoidHom

theorem unit_scalar (M : A₀) (b : B) (x : M.obj) :
    unitValue p M (act M.property b x) =
      act ((F).obj M).property (φ b) (unitValue p M x) := by
  apply move_scalar _ _ _ _ _ b x
  intro a m
  let g := ((E₀).unit.app M.obj).hom
  change inclusion ((F).obj M) (g (a • m)) = _
  rw [map_smul, substitute_polynomial, act_polynomial]
  rfl

theorem unit_horizontal (M : A₀) (m : M.obj) :
    ((F).obj M).obj.conn.op (unitValue p M m) = 0 :=
  (show invariant ((F).obj M).obj from (E₀).unit.app M.obj m).property

end
end GLCAffineCartier.Punctured
