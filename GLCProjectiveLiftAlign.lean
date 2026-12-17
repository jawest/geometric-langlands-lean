import GLCProjectiveLiftMaps

/-! Equal transition and potential coordinates give an actual isomorphism of the chart and overlap modules with their operators. -/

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

variable {k} {U V : Atlas k}

section
variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  [Module (DualNumber R) M] [Module (DualNumber R) N] [Module.Projective (DualNumber R) M]
  [Module.Projective (DualNumber R) N] {q : Reduction (thick R) M} {r : Reduction (thick R) N}

def align (x : Lift q) (y : Lift r) : M ≃ₗ[DualNumber R] N :=
  (trivialize q x).symm.trans (trivialize r y)

theorem align_smul (x : Lift q) (y : Lift r) (a : DualNumber R) :
    align x y (a • x.val) = a • y.val :=
  congrArg (trivialize r y) ((trivialize q x).symm_apply_apply a)

theorem align_basis (x : Lift q) (y : Lift r) : align x y x.val = y.val := by
  simpa only [one_smul] using align_smul x y 1

theorem align_red (x : Lift q) (y : Lift r) (m : M) : r.read (align x y m) = q.read m := by
  obtain ⟨a,rfl⟩ := spans q x m
  rw [LinearMap.toSpanSingleton_apply, align_smul, r.scale, q.scale, x.property, y.property]

theorem align_op {D : R → R} (d : Operator D q) (e : Operator D r)
    (x : Lift q) (y : Lift r) (h : potential d x = potential e y) (m : M) :
    e.op (align x y m) = align x y (d.op m) := by
  obtain ⟨a,rfl⟩ := spans q x m
  rw [LinearMap.toSpanSingleton_apply, align_smul, in_basis, in_basis, h, align_smul]

end

def identify (x : Generator U) (y : Generator V)
    (ht : (crossing U x).val = (crossing V y).val)
    (ha : potential U.nabla x = potential V.nabla y) : Matching U V where
  chart := align x y
  meet := align (atRight U x) (atRight V y)
  red := align_red x y
  redL := align_red _ _
  op := align_op _ _ x y ha
  opL := align_op _ _ _ _ (by rw [right_potential, right_potential, ha])
  zero m := by
    obtain ⟨a,rfl⟩ := spans U.red x m
    rw [LinearMap.toSpanSingleton_apply, align_smul, V.zero_smul, U.zero_smul,
      ← cross_apply U x, ht, ← cross_apply V y, map_smul, map_smul]
    exact congrArg (fun n => extend (Cup.left k) a • (crossing V y).val.val • n)
      (align_basis (atRight U x) (atRight V y)).symm
  infinity m := by
    obtain ⟨a,rfl⟩ := spans U.red x m
    rw [LinearMap.toSpanSingleton_apply, align_smul, V.infinity_smul, U.infinity_smul]
    exact (align_smul (atRight U x) (atRight V y) _).symm

theorem determined {f g : U ⟶ V} (x : Generator U) (h : f.chart x.val = g.chart x.val) : f = g := by
  apply matching_ext
  · intro m
    obtain ⟨a,rfl⟩ := spans U.red x m
    rw [LinearMap.toSpanSingleton_apply, map_smul, map_smul, h]
  · intro n
    obtain ⟨a,rfl⟩ := spans U.redL (atRight U x) n
    rw [LinearMap.toSpanSingleton_apply, map_smul, map_smul]
    exact congrArg (fun z => a • z)
      ((f.infinity x.val).symm.trans ((congrArg V.infinity h).trans (g.infinity x.val)))

end
end GLC1.ProjectiveLine.InfLine
