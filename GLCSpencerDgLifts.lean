import GLCSpencerDgMatrix
import GLCSpencerDgCochain

/-! The local dg comparison in degrees zero and one. A product a b means apply b first. The minus sign on one-forms compensates for the differential on endomorphisms. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open CochainComplex.HomComplex CategoryTheory
open GLC1.ProjectiveLine MatCup
variable {k R S : Type u} [Field k] [Ring R] [Algebra k R] [CommRing S] [Algebra k S]
  (μ : S →ₐ[k] R) (D : R)

def lift0 (a : Mat S) : End k D 0 := diag k D (matrix μ a)
def lift1 (a : Mat S) : End k D 1 := up k D (-matrix μ a)

theorem lift_unit : lift0 μ D 1 = Cochain.ofHom (𝟙 (Two.resolution k D)) := by
  rw [lift0,matrix_one]
  apply ext0 <;> rfl

theorem lift0_add (a b : Mat S) : lift0 μ D (a+b) = lift0 μ D a + lift0 μ D b := by
  rw [lift0,matrix_add]
  apply ext0 <;> rfl

theorem lift1_add (a b : Mat S) : lift1 μ D (a+b) = lift1 μ D a + lift1 μ D b := by
  have h : -(matrix μ a + matrix μ b) = -matrix μ a + -matrix μ b := by abel
  rw [lift1,matrix_add,h]
  apply ext1
  rfl

theorem lift_d (d : S → S) (h : ∀ p, μ p * D - D * μ p = -μ (d p)) (a : Mat S) :
    δ 0 1 (lift0 μ D a) = lift1 μ D (a.map d) := by
  rw [lift0,differential,matrix_commutator μ D d h]
  rfl

theorem lift_closed (a : Mat S) : δ 1 2 (lift1 μ D a) = 0 := high k D _

theorem product00 (a b : Mat S) :
    (lift0 μ D b).comp (lift0 μ D a) (show (0:ℤ)+0=0 from rfl) = lift0 μ D (a*b) := by
  unfold lift0
  rw [← matrix_mul]
  apply ext0 <;> rfl

theorem product01 (a b : Mat S) :
    (lift1 μ D b).comp (lift0 μ D a) (show (1:ℤ)+0=1 from rfl) = lift1 μ D (a*b) := by
  apply ext1
  change ModuleCat.ofHom ((matrix μ a).comp (-matrix μ b)) =
    ModuleCat.ofHom (-matrix μ (a*b))
  rw [LinearMap.comp_neg,matrix_mul]

theorem product10 (a b : Mat S) :
    (lift0 μ D b).comp (lift1 μ D a) (show (0:ℤ)+1=1 from rfl) = lift1 μ D (a*b) := by
  apply ext1
  change ModuleCat.ofHom ((-matrix μ a).comp (matrix μ b)) =
    ModuleCat.ofHom (-matrix μ (a*b))
  rw [LinearMap.neg_comp,matrix_mul]

theorem product11 (a b : Mat S) :
    (lift1 μ D b).comp (lift1 μ D a) (show (1:ℤ)+1=2 from rfl) = 0 := high k D _

end
end GLCSpencer.LocalDg
