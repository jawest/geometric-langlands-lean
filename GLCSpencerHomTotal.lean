import GLCSpencerHomSquare

/-! Signed Čech total of Spencer Hom with the square-zero line in degree −1. The additional deformation shift is [1]. -/

namespace GLCSpencer.Compare
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

open GLCLaurent LaurentPolynomial
open GLC1.ProjectiveLine TwoChart Cech DeRham
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
open CategoryTheory Cartier.Augmentation

abbrev Mix := Pair k × HL k

def first : Pair k →ₗ[k] Mix k := (pairD k).prod (delta0 k)

def last : Mix k →ₗ[k] HL k :=
  (delta1 k).comp (LinearMap.fst _ _ _) - (dl k).comp (LinearMap.snd _ _ _)

theorem last_first (g : Pair k) : last k (first k g) = 0 :=
  sub_eq_zero.mpr (commute k g)

/-- The signs compensate for the shift placing the local e₀ cochains in degree −1. -/
def source : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (-first k)) (ModuleCat.ofHom (-last k)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change -(last k (-(first k g))) = 0
    rw [map_neg,neg_neg,last_first])

abbrev rawHom := window (source k)
def totalHom := (rawHom k)⟦(1 : ℤ)⟧

theorem d_first (g : Pair k) : ((totalHom k).d (-1) 0).hom g = first k g := by
  change (Int.negOnePow 1 • (rawHom k).d 0 1).hom g = _
  rw [show (rawHom k).d 0 1 = (source k).f from CochainComplex.of_d _ _ _ 0,
    Int.negOnePow_one, Units.neg_smul, one_smul]
  exact neg_neg _

theorem d_last (s : Mix k) : ((totalHom k).d 0 1).hom s = last k s := by
  change (Int.negOnePow 1 • (rawHom k).d 1 2).hom s = _
  rw [show (rawHom k).d 1 2 = (source k).g from CochainComplex.of_d _ _ _ 1,
    Int.negOnePow_one, Units.neg_smul, one_smul]
  exact neg_neg _

def mixEquiv : Mix k ≃ₗ[k] Linearized.Variations k :=
  (forms k).prodCongr (edge k)

theorem gauge_compare (g : Pair k) :
    mixEquiv k (first k g) = Linearized.gauge k (functions k g) :=
  Prod.ext (chart_square k g) (compare_zero k g)

theorem defect_compare (s : Mix k) :
    edge k (last k s) = Linearized.defect k (mixEquiv k s) := by
  change edge k (delta1 k s.1 - dl k s.2) =
    sectionDifference k (-2) (forms k s.1) - overlapD k (edge k s.2)
  rw [map_sub,compare_one,edge_square]

def comparison : source k ≅ Linearized.presentation k :=
  ShortComplex.isoMk (functions k).toModuleIso (mixEquiv k).toModuleIso (edge k).toModuleIso
    (by
      symm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      change mixEquiv k (-first k g) = -Linearized.gauge k (functions k g)
      rw [map_neg,gauge_compare])
    (by
      symm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      change edge k (-last k s) = -Linearized.defect k (mixEquiv k s)
      rw [map_neg,defect_compare])

def homComparison : totalHom k ≅ Linearized.tangent k :=
  (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso (Linearized.extend (comparison k))

end
end GLCSpencer.Compare
