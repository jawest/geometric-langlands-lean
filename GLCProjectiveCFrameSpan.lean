import GLCProjectiveCFrameSplit

/-! The split quotient lifts the reduced unit locally. A section with value one remains a basis on every smaller trivializing open. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k

variable {M : (Spec (CommRingCat.of ((Base k)[X]))).Modules}
  (r : (pull (fiber k)).obj M ≅ 𝒪 (Spec (CommRingCat.of k[X])))

def value (U : (T).Opens) (m : Sec M U) : Γ(R,ι₀ ⁻¹ᵁ U) :=
  (leg ι₀ r).val.app (op U) m

theorem value_smul (U : (T).Opens) (a : Γ(T,U)) (m : Sec M U) :
    value r U (a • m) = reduceOn U a * value r U m :=
  ((leg ι₀ r).val.app (op U)).hom.map_smul a m

theorem value_res {U V : (T).Opens} (h : V ≤ U) (m : Sec M U) (hm : value r U m = 1) :
    value r V (M.val.map (homOfLE h).op m) = 1 := by
  unfold value
  rw [PresheafOfModules.naturality_apply]
  change ((R).presheaf.map (homOfLE ((ι₀).preimage_le_preimage_of_le h)).op).hom (value r U m) = 1
  rw [hm,map_one]

theorem value_sub (U : (T).Opens) (m n : Sec M U) :
    value r U (m - n) = value r U m - value r U n :=
  map_sub ((leg ι₀ r).val.app (op U)).hom _ _

theorem local_lift (U : (T).Opens) (e : (pull U.ι).obj M ≅ 𝒪 U.toScheme) :
    ∃ m : Sec M U, value r U m = 1 :=
  leg_onto ι₀ r U e (fun a => ⟨up U a,drop_split U a⟩) (1 : Γ(R,ι₀ ⁻¹ᵁ U))

theorem local_basis (U : (T).Opens) (e : (pull U.ι).obj M ≅ 𝒪 U.toScheme)
    (V : (T).Opens) (h : V ≤ U) (m : Sec M V) (hm : value r V m = 1) :
    Function.Bijective (fun a : Γ(T,V) => a • m) := by
  have b := leg_bijective U.ι e V (by rwa [Scheme.Opens.opensRange_ι])
  letI := U.ι.isIso_app V (by rwa [Scheme.Opens.opensRange_ι])
  have d := ConcreteCategory.bijective_of_isIso (U.ι.app V)
  obtain ⟨x,hx⟩ := b.2 (1 : Γ(U.toScheme,U.ι ⁻¹ᵁ V))
  have eq (a : Γ(T,V)) : (leg U.ι e).val.app (op V) (a • x) = U.ι.app V a :=
    (((leg U.ι e).val.app (op V)).hom.map_smul a x).trans (by
      rw [hx]
      exact mul_one (U.ι.app V a))
  have basis : Function.Bijective (fun a : Γ(T,V) => a • x) := by
    constructor
    · intro a c hac
      exact d.1 ((eq a).symm.trans ((congrArg ((leg U.ι e).val.app (op V)) hac).trans (eq c)))
    · intro y
      obtain ⟨a,ha⟩ := d.2 ((leg U.ι e).val.app (op V) y)
      exact ⟨a,b.1 ((eq a).trans ha)⟩
  obtain ⟨a,ha⟩ := basis.2 m
  change a • x = m at ha
  rw [← ha, value_smul] at hm
  have u := lift_unit V a (isUnit_of_mul_eq_one _ _ hm)
  rw [← ha]
  simp only [← mul_smul]
  exact basis.comp (show Function.Bijective (fun c => c * a) from
    ⟨fun _ _ t => u.mul_right_cancel t,fun c =>
      ⟨c * (u.unit⁻¹).val,by dsimp only;rw [mul_assoc,show (u.unit⁻¹).val * a = 1 from u.unit.inv_mul,mul_one]⟩⟩)

end
end GLC1.ProjectiveLine.CFrame
