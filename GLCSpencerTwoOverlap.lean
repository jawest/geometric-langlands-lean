import GLCSpencerTwoMaps
import GLCSpencerTwoShear
import GLCSpencerHomClass

/-! The genuine square-zero overlap automorphism on the tensored Spencer complex. The coefficient matrix acts on the copies, while the operator acts on each free generator by right multiplication. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open GLC1.ProjectiveLine MatCup
variable (k : Type u) [Field k] {R : Type u} [Ring R] [Algebra k R]
variable {M : Type u} [AddCommGroup M] [Module k M] [Module R M] [SMulCommClass k R M]
open Compare

def block (H : R) (a : Mat k) : Hom k R R :=
  (entries k R R).symm (Matrix.of fun i j => a i j • rightD H)

def twistTwo (d H : R) (a : Mat k) :=
  shear (twice k (rightD d)) (block k H a)

def project (d H : R) (a : Mat k) (ev : R →ₗ[R] M) : Hom k R M :=
  (twice k ev).comp (extract (twice k (rightD d)) (twistTwo k d H a).hom)

theorem project_entries [IsScalarTower k R M] [SMulCommClass R k M]
    (d H : R) (a : Mat k) (ev : R →ₗ[R] M) (i j : Fin 2) :
    entries k R M (project k d H a ev) i j = a i j • ev.comp (rightD H) := by
  rw [project,twistTwo,extract_change,post,block,AddEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  exact ev.map_smul_of_tower (a i j) (rightD H x)

local notation "B" => GLCLaurent.finiteOrder k
local notation "L" => LaurentPolynomial k

def projected (a : Mat k) : Hom k (B) (L) :=
  project k (dL k) (GLCSpencer.pole k) a (evalL k)

theorem scalar_projection :
    (evalL k).comp (rightD (GLCSpencer.pole k)) = overlapMap k := by
  apply (readL k).injective
  rw [overlap_one]
  change evalL k (1 * GLCSpencer.pole k) = _
  rw [one_mul]
  exact eval_mulL k _

theorem projected_entries (a : Mat k) (i j : Fin 2) :
    entries k (B) (L) (projected k a) i j = a i j • overlapMap k := by
  rw [projected,project_entries,scalar_projection]

end
end GLCSpencer.Two
