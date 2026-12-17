import GLCProjectiveCartierTotalRows

/-! Recover chart and intersection sections from the actual opens via the pushforward trivializations. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open GLCSchemeModulePullback
open Equalizer
open scoped Cech

variable {k} {U V : (model k).Opens}

theorem res_res (M : (model k).Modules) (e : V ≤ U) (x : S k M ⊤) :
    res M e (res M le_top x) = res M le_top x := by
  let a := (homOfLE (show U ≤ ⊤ from le_top)).op
  let b := (homOfLE e).op
  change (M.val.presheaf.map a ≫ M.val.presheaf.map b) x = _
  rw [← Functor.map_comp]
  rfl

private theorem bijective {T : Scheme.{u}} (N : T.Modules)
    (V : T.Opens) (h : V = ⊤) :
    Function.Bijective (fun x : N.val.obj (op ⊤) =>
      N.val.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op x) := by
  subst V
  change Function.Bijective (N.val.presheaf.map (𝟙 (op ⊤)))
  rw [N.val.presheaf.map_id]
  exact Function.bijective_id

theorem push_bijective {T : Scheme.{u}} (f : T ⟶ model k) (N : T.Modules)
    (e : f ⁻¹ᵁ U = ⊤) : Function.Bijective (res ((push f).obj N) (show U ≤ ⊤ from le_top)) :=
  bijective N _ e

variable (k)
theorem covers_chart (i : Side.{u}) : chartMap k i ⁻¹ᵁ chart k i = ⊤ := by
  ext x
  exact iff_of_true ⟨x, rfl⟩ trivial

theorem covers_meet : inclusion k ⁻¹ᵁ meet k = ⊤ := by
  ext x
  refine iff_of_true ⟨⟨(Twist.projection k Side.zero).base x, rfl⟩,
    ⟨(Twist.projection k Side.infinity).base x, ?_⟩⟩ trivial
  exact congrArg (fun g : (Overlap.punctured k).toScheme ⟶ model k => g.base x) (Twist.intersection k).w.symm

private def topScalar : k →+* (Z).ringCatSheaf.val.obj (op ⊤) := Sections.baseScalars k
section
attribute [-instance] moduleS
private def topModule (M : (Z).Modules) : Module k (S k M ⊤) :=
  Module.compHom (S k M ⊤) (topScalar k)
end
private def topRes (M : (Z).Modules) (U : (Z).Opens)
    (b : Function.Bijective (res M (show U ≤ ⊤ from le_top))) :
    letI : Module k (S k M ⊤) := topModule k M
    S k M ⊤ ≃ₗ[k] S k M U := by
  letI : Module k (S k M ⊤) := topModule k M
  let g : S k M ⊤ →ₗ[k] S k M U :=
    { toFun := M.val.map (homOfLE (show U ≤ ⊤ from le_top)).op
      map_add' := fun x y => by apply map_add
      map_smul' := fun a x => M.val.map_smul (homOfLE (show U ≤ ⊤ from le_top)).op
        (topScalar k a) x }
  exact LinearEquiv.ofBijective g b

def chartRes (i : Side.{u}) :
    Cech.Chart k i ≃ₗ[k] S k (chartPush k i) (chart k i) :=
  topRes k _ _ (push_bijective _ _ (covers_chart k i))

def meetRes : Cech.Intersection k ≃ₗ[k] S k (overlapPush k) (meet k) :=
  topRes k _ _ (push_bijective _ _ (covers_meet k))

end
end GLC1.ProjectiveLine.Cartier.Pushed
