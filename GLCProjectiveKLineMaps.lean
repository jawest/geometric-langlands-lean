import GLCProjectiveKLineChange

/-! An intertwining square forces the map on targets to be the unique tensor map. The proof uses all local differential generators. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
namespace GLC1.ProjectiveLine.KLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KUniversal Cohomology
variable {k : Type u} [Field k]
local notation "Z" => space k
local notation "S₀" => sectionsForms (base k)

open GLCAffineCartier.Signed (onSecond)
variable {M N P Q : (space k).Modules} {d : underlying M ⟶ underlying N}
  {d' : underlying P ⟶ underlying Q}

theorem tensor_square {B : Bilinear (omega k) M N} {C : Bilinear (omega k) P Q}
    (h : Law (differential k) d B) (j : Law (differential k) d' C)
    (a : M ⟶ P) (c : N ⟶ Q) (sq : d ≫ forgetMap c = forgetMap a ≫ d') :
    ∀ U w m, c.val.app (op U) (B.app U w m) = C.app U w (a.val.app (op U) m) := by
  have local_eq (V : (Z).Opens) (r : Γ(Z,V)) (x : Sec M V) :
      c.val.app (op V) (B.app V ((differential k).app V r) x) =
        C.app V ((differential k).app V r) (a.val.app (op V) x) := by
    have he (y : Sec M V) : c.val.app (op V) (act d V y) = act d' V (a.val.app (op V) y) :=
      congrArg (fun f : underlying M ⟶ underlying Q => f.val.app (op V) y) sq
    have ht := he (r • x)
    rw [h V r x, map_add, map_smul, he, map_smul, j V r _] at ht
    exact add_right_cancel ht
  intro U w m
  apply (KUniversal.atlas k).detect (N := Q) (U := U)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, B.res, C.res, ← PresheafOfModules.naturality_apply]
  obtain ⟨s,r,hr⟩ := generator (differential k) (coordinate_basis k) V hv ((omega k).val.map i.op w)
  rw [← hr, map_smul, LinearMap.smul_apply, map_smul, local_eq, map_smul, LinearMap.smul_apply]

theorem tensor_unique {B : Bilinear (omega k) M N} {C : Bilinear (omega k) P Q}
    (hb : IsTensor B) (h : Law (differential k) d B) (j : Law (differential k) d' C)
    (a : M ⟶ P) (c : N ⟶ Q) (sq : d ≫ forgetMap c = forgetMap a ≫ d') :
    c = (hb Q (onSecond C a)).exists.choose :=
  (hb Q (onSecond C a)).unique (tensor_square h j a c sq) (hb Q (onSecond C a)).exists.choose_spec

end
end GLC1.ProjectiveLine.KLine
