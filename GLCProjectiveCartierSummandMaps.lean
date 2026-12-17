import GLCProjectiveCartierSummandBasis

/-! The chart inclusions and coefficient projections respect restriction.
The overlap is written in the Laurent coordinate of the zero chart. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k

def modeAt (z : ℤ) : Data k where
  chart := ordinary k[X]
  common := ⟨ModuleCat.of L₀ L₀, SheafOfModules.unit (Spec (.of L₀)).ringCatSheaf,
    GLCAffineTildeUnit.sheafIso⟩
  res s := {
    toFun x := Forms.chartRing k s x * T (edgeDegree z s)
    map_add' x y := by
      change Forms.chartRing k s ((show k[X] from x) + (show k[X] from y)) * _ = _
      rw [map_add, add_mul]
    map_smul' r x := by
      change Forms.chartRing k s (r * (show k[X] from x)) * _ =
        Forms.chartRing k s r * (Forms.chartRing k s x * _)
      rw [map_mul, mul_assoc] }

def mode (i : Fin p) : Data k := modeAt k (weight p i)

/-- Compatible polynomial and Laurent bases for the direct image of a
rank-one object. Each column specifies its own infinity transition. -/
structure ModeBasis (M : Data k) (w : Fin p → ℤ) where
  poly : Side.{u} → Basis (Fin p) k[X] M.chart.M
  common : Basis (Fin p) L₀ M.common.M
  compat : ∀ s i, M.res s (poly s i) = (T (edgeDegree (w i) s) : L₀) • common i

namespace ModeBasis
variable {k p} {M : Data k} {w : Fin p → ℤ} (q : ModeBasis k p M w)
section
omit [NeZero p]
def insert (i : Fin p) : Data.Arrow (modeAt k (w i)) M where
  poly s := LinearMap.toSpanSingleton k[X] M.chart.M (q.poly s i)
  laurent := LinearMap.toSpanSingleton L₀ M.common.M (q.common i)
  compat s x := by
    change M.res s ((show k[X] from x) • q.poly s i) =
      (Forms.chartRing k s x * T (edgeDegree (w i) s)) • q.common i
    rw [map_smulₛₗ, q.compat, mul_smul]
    rfl

private theorem read_basis (s : Side.{u}) (i : Fin p) :
    ((modeAt k (w i)).res s).comp ((q.poly s).coord i) =
      ((q.common).coord i).comp (M.res s) := by
  apply (q.poly s).ext
  intro r
  change Forms.chartRing k s ((q.poly s).coord i (q.poly s r)) * T (edgeDegree (w i) s) =
    (q.common).coord i (M.res s (q.poly s r))
  rw [q.compat]
  rw [map_smul, Basis.coord_apply, Basis.coord_apply, Basis.repr_self, Basis.repr_self]
  by_cases h : r = i
  · subst r
    simp
  · simp [Finsupp.single_apply, h, Ne.symm h]

def project (i : Fin p) : Data.Arrow M (modeAt k (w i)) where
  poly s := (q.poly s).coord i
  laurent := (q.common).coord i
  compat s x := DFunLike.congr_fun (read_basis q s i) x

theorem diagonal (i : Fin p) :
    (insert q i).globalMap ≫ (project q i).globalMap = 𝟙 _ := by
  apply Data.Arrow.comp_id
  intro s x
  change (q.poly s).coord i ((show k[X] from x) • q.poly s i) = (show k[X] from x)
  rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

theorem off_diagonal (i r : Fin p) (h : i ≠ r) :
    (insert q i).globalMap ≫ (project q r).globalMap = 0 := by
  apply Data.Arrow.comp_zero
  intro s x
  change (q.poly s).coord r ((show k[X] from x) • q.poly s i) = (0 : k[X])
  rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne h, smul_zero]

theorem reconstruction (s : Side.{u}) (x : M.chart.M) :
    ∑ i : Fin p, (insert q i).poly s ((project q i).poly s x) = x :=
  (q.poly s).sum_repr x

end
end ModeBasis

local notation "U" => upstairs k p 1
local notation "D" i => mode k p i

def functionBasis : ModeBasis k p U (weight p) :=
  ⟨basis k p, commonBasis k p, basis_res k p⟩

def insert (i : Fin p) : Data.Arrow (D i) U := (functionBasis k p).insert i

def project (i : Fin p) : Data.Arrow U (D i) := (functionBasis k p).project i

theorem diagonal (i : Fin p) :
    (insert k p i).globalMap ≫ (project k p i).globalMap = 𝟙 _ :=
  (functionBasis k p).diagonal i

theorem off_diagonal (i r : Fin p) (h : i ≠ r) :
    (insert k p i).globalMap ≫ (project k p r).globalMap = 0 :=
  (functionBasis k p).off_diagonal i r h

theorem reconstruction (s : Side.{u}) (x : (U).chart.M) :
    ∑ i : Fin p, (insert k p i).poly s ((project k p i).poly s x) = x :=
  (functionBasis k p).reconstruction s x

end
end GLC1.ProjectiveLine.Cartier.PowerSum
