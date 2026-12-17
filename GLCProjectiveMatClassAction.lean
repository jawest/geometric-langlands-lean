import GLCProjectiveMatCohomology
import GLCProjectiveMatConjugate

/-! Conjugation acts on actual cycles and classes. Both comparisons carry it to the ordinary adjoint action, also after framing. -/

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

variable (b : Bool) (g : GLtwo k)

theorem act_lower (x : Cochains k) : lower k (act k g x) = act k g (lower k x) :=
  natural k g (lowerOne k) x

def actSource (x : source k b) : source k b :=
  ⟨act k g x.val, (source_iff k b _).mpr fun h => by
    rw [act_eval, (source_iff k b _).mp x.property h, act_zero]⟩

def actTarget (a : target k b) : target k b :=
  ⟨act k g a.val, (target_iff k b _).mpr fun h => by
    rw [act_origin, (target_iff k b _).mp a.property h, act_zero]⟩

theorem project_act (x : source k b) :
    project k b (actSource k b g x) = actTarget k b g (project k b x) :=
  Subtype.ext (act_coeff k g x.val)

theorem embed_act (a : target k b) :
    actSource k b g (embed k b a) = embed k b (actTarget k b g a) :=
  Subtype.ext (act_inc k g a.val)

def actCycle (x : Cycles k b) : Cycles k b :=
  ⟨actSource k b g x.val, LinearMap.mem_ker.mpr (Subtype.ext
    (show d k (act k g x.val.val) = 0 by rw [act_d, cycle_eq, act_zero]))⟩

def actClass (x : Cohomology k b) : Cohomology k b :=
  (classify k b).symm (actTarget k b g (classify k b x))

theorem act_mk (x : Cycles k b) :
    actClass k b g (classOf k b x) = classOf k b (actCycle k b g x) :=
  (classify k b).injective (((classify k b).apply_symm_apply
    (actTarget k b g (classify k b (classOf k b x)))).trans (project_act k b g x.val).symm)

theorem unframed_act (x : Cohomology k false) :
    unframed k (actClass k false g x) =
      constant k g.val * unframed k x * constant k g.inv :=
  (congrArg (fun a : target k false => a.val) ((classify k false).apply_symm_apply
    (actTarget k false g (classify k false x)))).trans (act_modes k g (unframed k x))

theorem framed_act (x : Cohomology k true) :
    framed k (actClass k true g x) = g.val * framed k x * g.inv :=
  (congrArg (fun a : target k true => residue k a.val) ((classify k true).apply_symm_apply
    (actTarget k true g (classify k true x)))).trans
    ((natural k g (TrivSqZeroExt.sndHom k k) (classify k true x).val).trans
      (act_mat k g (framed k x)))

end
end GLC1.ProjectiveLine.MatCup
