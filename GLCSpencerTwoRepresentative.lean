import GLCSpencerTwoOverlap
import GLCSpencerTwoBasis
import GLCSpencerTwoTotal
import GLCSpencerTwoRestrictions

/-! Project 1+b on the Laurent overlap and compare its pure degree-zero entry with the entire matrix logarithm. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open GLC1.ProjectiveLine MatCup Cech Compare TwoChart
variable (k : Type u) [Field k]
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k

def endTerm : HL k →ₗ[k] Row k :=
  (LinearMap.inr k (Pair k) (Mix k × HL k)).comp (LinearMap.inr k (Mix k) (HL k))

def terminal (f : EdgeHom k) : Total k :=
  (endTerm k).mapMatrix (entries k (B) (L) f)

def witness (a : Mat k) := terminal k (projected k a)

theorem witness_entry (a : Mat k) (i j : Fin 2) :
    witness k a i j = (0,0,a i j • overlapMap k) := by
  change endTerm k (entries k (B) (L) (projected k a) i j) = _
  rw [projected_entries]
  rfl

theorem end_translate (c : k) :
    translate k (0,0,c • overlapMap k) =
      Cup.includeModes k (TrivSqZeroExt.inr c) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change functions k 0 = DeRham.diagonal k 0
    rw [map_zero,map_zero]
  · exact map_zero ((mixEquiv k).trans (Linearized.reorder k))
  · change edge k (c • overlapMap k) = Rigid.pole k c
    rw [map_smul,overlap_dlog,Rigid.pole_apply]

theorem logarithm (a : Mat k) : compareTotal k (witness k a) = logMatrix k a := by
  apply Matrix.ext
  intro i j
  change translate k (witness k a i j) = _
  rw [witness_entry,end_translate]
  rfl

theorem witness_closed (a : Mat k) : D k (witness k a) = 0 := by
  apply (compareTotal k).injective
  rw [comparison_d,logarithm,map_zero]
  exact closed k _

theorem witness_degree (a : Mat k) : Degree k 2 (compareTotal k (witness k a)) :=
  (logarithm k a).symm ▸ log_degree k a

theorem witness_action (g : GLtwo k) (a : Mat k) :
    act k g (witness k a) = witness k (g.val * a * g.inv) := by
  apply (compareTotal k).injective
  rw [comparison_act,logarithm,logarithm,act_log]

theorem terminal_conjugate (g : GLtwo k) (f : EdgeHom k) :
    terminal k (((basisMap k (B) (L) g.val).comp f).comp (basisMap k (B) (B) g.inv)) =
      act k g (terminal k f) := by
  rw [terminal,conjugate_entries]
  exact natural k g (endTerm k) _

end
end GLCSpencer.Two
