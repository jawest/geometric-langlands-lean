import GLCProjectiveMatContract
import GLCProjectiveMatReduction
import GLCProjectiveCupQuotient

/-! Compute both actual cycle quotients. Before framing, entrywise comparison lands in matrices of scalar cohomology. In the strict kernel only the internal degree-two matrix remains. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

variable (b : Bool)
abbrev Cycles := Z (diff k b)

theorem square (x : source k b) : diff k b (diff k b x) = 0 := Subtype.ext (d_squared k x.val)

abbrev Cohomology := Classes (diff k b) (square k b)

def representative (a : target k b) : Cycles k b :=
  ⟨embed k b a, LinearMap.mem_ker.mpr (Subtype.ext (closed k a.val))⟩

theorem project_diff (x : source k b) : project k b (diff k b x) = 0 := by
  apply Subtype.ext
  exact coeff_d k x.val

theorem diff_embed (x : target k b) : diff k b (embed k b x) = 0 :=
  LinearMap.mem_ker.mp (representative k b x).property

def classify : Cohomology k b ≃ₗ[k] target k b :=
  comparison (diff k b) (square k b) (project k b) (embed k b) (homotopy k b)
    (project_diff k b) (diff_embed k b)
    (project_embed k b) (sub_retract k b)

def classOf (x : Cycles k b) : Cohomology k b :=
  classMk (diff k b) (square k b) x

theorem classify_mk (x : Cycles k b) :
    (classify k b (classOf k b x)).val = coeff k x.val.val := rfl

theorem classify_inc (a : target k b) :
    classify k b (classOf k b (representative k b a)) = a :=
  project_embed k b a

def unframed : Cohomology k false ≃ₗ[k] Modes k :=
  (classify k false).trans Submodule.topEquiv

def framed : Cohomology k true ≃ₗ[k] Mat k :=
  (classify k true).trans (pureEquiv k)

theorem cycle_eq (x : Cycles k b) : d k x.val.val = 0 :=
  congrArg Subtype.val (LinearMap.mem_ker.mp x.property)

def component (x : Cycles k b) (i j : Fin 2) : Cup.Cycles k :=
  ⟨x.val.val i j, LinearMap.mem_ker.mpr
    (congrArg (fun a : Cochains k => a i j) (cycle_eq k b x))⟩

theorem entry_class (x : Cycles k b) (i j : Fin 2) :
    (classify k b (classOf k b x)).val i j =
      Cup.classify k (Submodule.Quotient.mk (component k b x i j)) := rfl

theorem framed_entry (x : Cycles k true) (i j : Fin 2) :
    framed k (classOf k true x) i j = DeRham.residue k (x.val.val i j).2.2 := rfl

end
end GLC1.ProjectiveLine.MatCup
