import GLCProjectiveMatSplit

/-! The entrywise homotopy always evaluates to zero. Thus the same formulas restrict to the strict kernels (b = true) and also work on the full spaces (b = false). -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

def lowerOne : C →ₗ[k] C where
  toFun := Cup.lower k
  map_add' x y := Prod.ext (map_add (Rigid.hOne k) x.2.1 y.2.1)
    (Prod.ext (map_add (Rigid.hTwo k) x.2.2 y.2.2) (zero_add _).symm)
  map_smul' a x := Prod.ext (map_smul (Rigid.hOne k) a x.2.1)
    (Prod.ext (map_smul (Rigid.hTwo k) a x.2.2) (smul_zero _).symm)

def lower : Cochains k →ₗ[k] Cochains k := (lowerOne k).mapMatrix

theorem lower_eval (x : Cochains k) : evaluate k (lower k x) = 0 :=
  Matrix.ext fun i j => Rigid.lift_based k (x i j).2.1.1

theorem one_retract (x : C) :
    x = lowerOne k (Cup.d k x) + Cup.d k (lowerOne k x) + Cup.includeModes k (Cup.coeff k x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1 = Rigid.hOne k (dZero k x.1) + 0 + diagonal k (Rigid.atZero k x.1)
    rw [add_zero, ← Rigid.level_zero]
  · change x.2.1 = Rigid.hTwo k (dOne k x.2.1) + dZero k (Rigid.hOne k x.2.1) + 0
    rw [add_zero, ← Rigid.level_one]
  · change x.2.2 = 0 + dOne k (Rigid.hTwo k x.2.2) + Rigid.pole k (DeRham.residue k x.2.2)
    rw [zero_add, ← Rigid.level_two]

theorem retract (x : Cochains k) :
    x = lower k (d k x) + d k (lower k x) + includeModes k (coeff k x) :=
  Matrix.ext fun i j => one_retract k (x i j)

def source (b : Bool) : Submodule k (Cochains k) := if b then strictKernel k else ⊤
def target (b : Bool) : Submodule k (Modes k) := if b then modeKernel k else ⊤

variable (b : Bool)

theorem source_iff (x : Cochains k) : x ∈ source k b ↔ (b = true → evaluate k x = 0) := by
  cases b <;> simp [source, strictKernel, LinearMap.mem_ker]

theorem target_iff (a : Modes k) : a ∈ target k b ↔ (b = true → origin k a = 0) := by
  cases b <;> simp [target, modeKernel, LinearMap.mem_ker]

def diff : source k b →ₗ[k] source k b :=
  ((d k).comp (source k b).subtype).codRestrict _ fun x =>
    (source_iff k b _).mpr (fun _ => eval_d k x.val)

def homotopy : source k b →ₗ[k] source k b :=
  ((lower k).comp (source k b).subtype).codRestrict _ fun x =>
    (source_iff k b _).mpr (fun _ => lower_eval k x.val)

def project : source k b →ₗ[k] target k b :=
  ((coeff k).comp (source k b).subtype).codRestrict _ fun x =>
    (target_iff k b _).mpr ((source_iff k b _).mp x.property)

def embed : target k b →ₗ[k] source k b :=
  ((includeModes k).comp (target k b).subtype).codRestrict _ fun x =>
    (source_iff k b _).mpr fun h => (eval_inc k _).trans ((target_iff k b _).mp x.property h)

theorem sub_retract (x : source k b) :
    x = homotopy k b (diff k b x) + diff k b (homotopy k b x) + embed k b (project k b x) :=
  Subtype.ext (retract k x.val)

theorem project_embed (a : target k b) : project k b (embed k b a) = a :=
  Subtype.ext (coeff_include k a.val)

end
end GLC1.ProjectiveLine.MatCup
