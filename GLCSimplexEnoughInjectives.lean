import GLCSimplexInjectiveAcyclic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Enough injectives in cosimplicial modules via the checked cofree family. -/
open CategoryTheory Simplicial
namespace GLCSimplexCofreeCochains
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
variable {A : Type u} [CommRing A]
variable {M : SimplexCategory → ModuleCat.{u} A}
variable {X Y : CosimplicialObject (ModuleCat.{u} A)}

/-- Assemble coefficient maps to the pointwise product of cofree objects. -/
def familyLift (g : ∀ Δ, X ⟶ cofree Δ (M Δ)) : X ⟶ family M where
  app Θ := ModuleCat.ofHom
    { toFun := fun x Δ => (g Δ).app Θ x
      map_add' := fun x y => by funext Δ; exact map_add ((g Δ).app Θ).hom x y
      map_smul' := fun r x => by funext Δ; exact map_smul ((g Δ).app Θ).hom r x }
  naturality := by
    intro Θ Ω a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext Δ
    exact CategoryTheory.congr_fun ((g Δ).naturality a) x

theorem familyLift_projection (g : ∀ Δ, X ⟶ cofree Δ (M Δ)) (Δ : SimplexCategory) :
    familyLift g ≫ projection M Δ = g Δ := rfl

theorem family_ext {f g : X ⟶ family M}
    (h : ∀ Δ, f ≫ projection M Δ = g ≫ projection M Δ) : f = g := by
  apply NatTrans.ext
  funext Θ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext Δ
  exact congrArg (fun k : X ⟶ cofree Δ (M Δ) => k.app Θ x) (h Δ)

theorem cofree_injective (Δ : SimplexCategory) (N : ModuleCat.{u} A) [Injective N] :
    Injective (cofree Δ N) :=
  (cofreeAdjunction (A := A) Δ).map_injective N inferInstance

theorem family_injective [∀ Δ, Injective (M Δ)] : Injective (family M) where
  factors {X Y} g f hf := by
    letI := hf
    letI : ∀ Δ, Injective (cofree Δ (M Δ)) := fun Δ => cofree_injective Δ (M Δ)
    let h := familyLift (fun Δ => Injective.factorThru (g ≫ projection M Δ) f)
    refine ⟨h, family_ext (fun Δ => ?_)⟩
    rw [Category.assoc, familyLift_projection, Injective.comp_factorThru]

/-- The actual category of cosimplicial modules has enough injectives. -/
theorem enoughInjectives [EnoughInjectives (ModuleCat.{u} A)] : EnoughInjectives (CosimplicialObject (ModuleCat.{u} A)) where
  presentation X := by
    let M := fun Δ => Injective.under (X.obj Δ)
    let g : ∀ Δ, X ⟶ cofree Δ (M Δ) :=
      fun Δ => extend Δ X (M Δ) (Injective.ι (X.obj Δ))
    let i := familyLift g
    haveI : Mono i := by
      haveI : ∀ Θ, Mono (i.app Θ) := fun Θ => by
        apply (ModuleCat.mono_iff_injective _).mpr
        intro x y e
        have he := congrArg (fun k : ∀ Δ, (Θ ⟶ Δ) → M Δ => k Θ (𝟙 Θ)) e
        change Injective.ι (X.obj Θ) (X.map (𝟙 Θ) x) =
          Injective.ι (X.obj Θ) (X.map (𝟙 Θ) y) at he
        rw [X.map_id] at he
        exact (ModuleCat.mono_iff_injective (Injective.ι (X.obj Θ))).mp inferInstance he
      exact NatTrans.mono_of_mono_app i
    exact ⟨⟨family M, family_injective, i, inferInstance⟩⟩

end
end GLCSimplexCofreeCochains
