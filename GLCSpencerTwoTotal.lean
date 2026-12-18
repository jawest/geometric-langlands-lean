import GLCSpencerHomClass
import GLCProjectiveMatClassAction
import GLCProjectiveMatRoot

/-! All three terms of the shifted Spencer Hom total, retained entrywise. The differential has the signs of the deformation shift [1]. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open GLC1.ProjectiveLine MatCup DeRham Compare Cech
variable (k : Type u) [Field k]

/-- Degrees −2, −1, 0, corresponding to matrix de Rham degrees 0, 1, 2. -/
abbrev Row := Pair k × Mix k × HL k
abbrev Total := Mat (Row k)

def diffOne : Row k →ₗ[k] Row k :=
  (0 : Row k →ₗ[k] Pair k).prod
    (((-first k).comp (LinearMap.fst _ _ _)).prod
      ((-last k).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))))

def translate : Row k ≃ₗ[k] Cup.Cochains k :=
  (functions k).prodCongr
    (((mixEquiv k).trans (Linearized.reorder k)).prodCongr (edge k))

theorem signed_entry (x : Row k) :
    translate k (diffOne k x) = Cup.d k (translate k x) := by
  refine Prod.ext (map_zero (functions k)) (Prod.ext ?_ ?_)
  · change Linearized.reorder k (mixEquiv k (-Compare.first k x.1)) = dZero k (functions k x.1)
    rw [map_neg,gauge_compare,map_neg,Linearized.reorder_apply]
    exact Prod.ext (neg_neg _) (neg_neg _)
  · change edge k (-Compare.last k x.2.1) = dOne k (Linearized.reorder k (mixEquiv k x.2.1))
    rw [map_neg,defect_compare,dOne_apply,Linearized.reorder_apply]
    change -(Cech.sectionDifference k (-2) (mixEquiv k x.2.1).1 -
      overlapD k (mixEquiv k x.2.1).2) =
      Cech.sectionDifference k (-2) (-(mixEquiv k x.2.1).1) -
      overlapD k (-(mixEquiv k x.2.1).2)
    rw [map_neg,map_neg,neg_sub_neg,neg_sub]

def compareTotal : Total k ≃ₗ[k] MatCup.Cochains k := (translate k).mapMatrix

def D : Total k →ₗ[k] Total k := (diffOne k).mapMatrix

theorem comparison_d (x : Total k) :
    compareTotal k (D k x) = MatCup.d k (compareTotal k x) :=
  Matrix.ext fun i j => signed_entry k (x i j)

theorem square_zero (x : Total k) : D k (D k x) = 0 := by
  apply (compareTotal k).injective
  rw [comparison_d,comparison_d,MatCup.d_squared,map_zero]

theorem comparison_act (g : GLtwo k) (x : Total k) :
    compareTotal k (act k g x) = act k g (compareTotal k x) :=
  natural k g (translate k).toLinearMap x

theorem differential_act (g : GLtwo k) (x : Total k) :
    D k (act k g x) = act k g (D k x) := natural k g (diffOne k) x

theorem comparison_conjugate (g : GLtwo k) (x : Total k) :
    compareTotal k (act k g x) =
      star k (sectionMap k g.val) (star k (compareTotal k x) (sectionMap k g.inv)) :=
  (comparison_act k g x).trans (conjugate k g _)

end
end GLCSpencer.Two
