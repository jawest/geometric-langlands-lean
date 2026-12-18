import GLCProjectiveInferVanish
import GLCProjectiveInferGenerator

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open KUniversal Cohomology KLine
open GLCAffineCartier.Signed (onSecond)
open GLCAffineCartier.Recovery (tensor_second)

variable {S F : (space k).Modules} (d : underlying S ⟶ underlying F)
    (hd : Connection (differential k) d) (x : Line k .geometric false)
    (a : S ≅ sectionsLine x)
local notation "Z" => space k

def trivialize : S ≅ sectionsLine (base k) := by
  let f : x ≅ base k := ⟨InfLine.normal x (base k),Groupoid.inv (InfLine.normal x (base k)),
    Groupoid.comp_inv _, Groupoid.inv_comp _⟩
  let g := (realization k false).mapIso f
  exact a ≪≫ (show sectionsLine x ≅ sectionsLine (base k) from g)

include hd in
theorem automatic :
    ∃ c : F ≅ sectionsForms x, d ≫ forgetMap c.hom = forgetMap a.hom ≫ nabla x := by
  obtain ⟨B,hB,h⟩ := intrinsic_iff.mp hd
  obtain ⟨C,hC,j⟩ := signed_connection x
  obtain ⟨c,hc⟩ := tensor_change hB (tensor_second a C hC)
  have small (U : (Z).Opens) (hu : (KUniversal.atlas k).small U) (m : Sec S U) :
      c.hom.val.app (op U) (act d U m) = act (nabla x) U (a.hom.val.app (op U) m) := by
    obtain ⟨r,s,rfl⟩ := generated (trivialize x a) U hu m
    let i := homOfLE (show U ≤ ⊤ from le_top)
    have ht : c.hom.val.app (op ⊤) (act d ⊤ s) =
        act (nabla x) ⊤ (a.hom.val.app (op ⊤) s) :=
      (form_zero x _).trans (form_zero x _).symm
    have hv := congrArg ((sectionsForms x).val.map i.op) ht
    dsimp only at hv
    rw [← PresheafOfModules.naturality_apply, act_res, act_res,
      ← PresheafOfModules.naturality_apply] at hv
    change c.hom.val.app (op U) (act d U (r • S.val.map i.op s)) =
      act (nabla x) U (a.hom.val.app (op U) (r • S.val.map i.op s))
    rw [h U, map_add, hc, (c.hom.val.app (op U)).hom.map_smul, hv,
      (a.hom.val.app (op U)).hom.map_smul, j U]
    rfl
  refine ⟨c,?_⟩
  apply (sheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro m
  change c.hom.val.app U (act d U.unop m) =
    act (nabla x) U.unop (a.hom.val.app U m)
  apply (KUniversal.atlas k).detect (N := sectionsForms x) (U := U.unop)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, act_res, act_res,
    ← PresheafOfModules.naturality_apply]
  exact small V hv _

end
end GLC1.ProjectiveLine.Infer
