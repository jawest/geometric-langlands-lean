import GLCProjectiveLiftEquivalence

/-! A rigidification is an evaluation functional on the actual chart module over the dual-number origin. A constant infinitesimal rescaling normalizes any lifted basis. -/

open CategoryTheory
namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber P
local notation "W" => DualNumber L

def originMap : P →+* k := (Polynomial.evalRingHom 0).comp (RingHom.fst _ _)

def atPoint : B →+* DualNumber k where
  toFun := extend (originMap k)
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_add' _ _ := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' a c := by
    refine TrivSqZeroExt.ext (map_mul (originMap k) _ _) ?_
    change originMap k (a.fst * c.snd + a.snd * c.fst) =
      originMap k a.fst * originMap k c.snd + originMap k a.snd * originMap k c.fst
    rw [map_add, map_mul, map_mul]

structure Pointed where
  atlas : Atlas k
  point : atlas.charts →+ DualNumber k
  scale : ∀ a : B, ∀ m, point (a • m) = atPoint k a * point m
  red : ∀ m, (point m).fst = originMap k (atlas.red.read m)

variable {k} (U : Pointed k)

abbrev Normalized := {x : Generator U.atlas // U.point x.val = 1}

def normalize (x : Generator U.atlas) : Normalized U := by
  let c := (U.point x.val).snd
  have hx : U.point x.val = (step c).val := by
    refine TrivSqZeroExt.ext ?_ rfl
    rw [U.red, x.property, map_one]
    rfl
  have hs : atPoint k (step (C (-c), (0 : k[X]))).val = (step (-c)).val := by
    refine TrivSqZeroExt.ext (map_one (originMap k)) ?_
    exact eval_C
  refine ⟨generators U.atlas.red x (C (-c),0), ?_⟩
  change U.point ((step (C (-c), (0 : k[X]))).val • x.val) = 1
  rw [U.scale, hs, hx, step_neg]
  exact (step c).inv_val

def fixedBasis : Normalized U := normalize U (pick U.atlas.red)

variable {U} {V : Pointed k}

def Preserves (U V : Pointed k) (f : U.atlas ⟶ V.atlas) : Prop :=
  ∀ m, V.point (f.chart m) = U.point m

theorem preserves_iff (f : U.atlas ⟶ V.atlas) (x : Normalized U) (y : Normalized V) :
    Preserves U V f ↔ atPoint k (factor f x.val y.val).val = 1 := by
  have h : V.point (f.chart x.val.val) = atPoint k (factor f x.val y.val).val := by
    rw [← factor_apply f x.val y.val, V.scale, y.property, mul_one]
  constructor
  · intro t
    rw [← h, t, x.property]
  · intro e m
    obtain ⟨a,rfl⟩ := spans U.atlas.red x.val m
    rw [LinearMap.toSpanSingleton_apply, map_smul, V.scale, U.scale, x.property, h, e]

theorem preserves_origin (f : U.atlas ⟶ V.atlas) (x : Normalized U) (y : Normalized V) :
    Preserves U V f ↔ Rigid.atZero k (showMap f x.val y.val).val = 0 := by
  rw [preserves_iff f x y, ← fixed_iff, ← show_unit]
  rfl

def marked (a : Line k .geometric true) : Pointed k where
  atlas := standard a
  point := (atPoint k).toAddMonoidHom
  scale s m := map_mul (atPoint k) s m
  red _ := rfl

end
end GLC1.ProjectiveLine.InfLine
