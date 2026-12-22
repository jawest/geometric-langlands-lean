import GLCSimplexCofreeContraction
import GLCSimplexCofreeAdjunction
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! Explicit effacement for the positive homology of the alternating coface complex. -/
open CategoryTheory Simplicial
namespace GLCSimplexCofreeCochains
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
variable {A : Type u} [CommRing A] (M : SimplexCategory → ModuleCat.{u} A)

/-- The pointwise product of all constituent cofree diagrams. -/
def family : CosimplicialObject (ModuleCat.{u} A) where
  obj Θ := ModuleCat.of A (∀ Δ : SimplexCategory, (Θ ⟶ Δ) → M Δ)
  map f := ModuleCat.ofHom
    { toFun := fun g Δ a => g Δ (f ≫ a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id Θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    funext Δ a
    change g Δ (𝟙 Θ ≫ a) = g Δ a
    rw [Category.id_comp]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext Δ a
    change x Δ ((f ≫ g) ≫ a) = x Δ (f ≫ (g ≫ a))
    rw [Category.assoc]

def projection (Δ : SimplexCategory) : family M ⟶ cofree Δ (M Δ) where
  app _ := ModuleCat.ofHom
    { toFun := fun x => x Δ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality := fun _ _ _ => rfl

variable (X : CosimplicialObject (ModuleCat.{u} A))

/-- The unit into the product of evaluation cofree diagrams. -/
def efface : X ⟶ family (fun Δ => X.obj Δ) where
  app Θ := ModuleCat.ofHom
    { toFun := fun x Δ a => X.map a x
      map_add' := fun x y => by funext Δ a; exact map_add (X.map a).hom x y
      map_smul' := fun r x => by funext Δ a; exact map_smul (X.map a).hom r x }
  naturality := by
    intro Θ Ω g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext Δ a
    change X.map a (X.map g x) = X.map (g ≫ a) x
    rw [X.map_comp]
    rfl

theorem efface_mono : Mono (efface X) := by
  haveI : ∀ Θ, Mono ((efface X).app Θ) := fun Θ => by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    have he := congrArg (fun f : ∀ Δ, (Θ ⟶ Δ) → X.obj Δ => f Θ (𝟙 Θ)) h
    change X.map (𝟙 Θ) x = X.map (𝟙 Θ) y at he
    rw [X.map_id] at he
    exact he
  exact NatTrans.mono_of_mono_app _

abbrev familyAlternating := AlgebraicTopology.AlternatingCofaceMapComplex.obj (family M)
local notation "K" => familyAlternating M

theorem family_d_read (p : ℕ) (Δ : SimplexCategory)
    (g : ∀ Θ, (⦋p⦌ ⟶ Θ) → M Θ) :
    ((K).d p (p+1) g : ∀ Θ, (⦋p+1⦌ ⟶ Θ) → M Θ) Δ =
      (alternating Δ (M Δ)).d p (p+1) (g Δ) := by
  have h := ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} A)).map
    (projection M Δ)).comm p (p+1)
  exact (CategoryTheory.congr_fun h g).symm

/-- The effacing family is exact in positive degrees, using the explicit
primitives in each coordinate rather than an abstract product-exactness axiom. -/
theorem family_exact_succ (p : ℕ) : (K).ExactAt (p+1) := by
  rw [HomologicalComplex.exactAt_iff' _ p (p+1) (p+2)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change Function.Exact ((K).d p (p+1)).hom ((K).d (p+1) (p+2)).hom
  intro x
  constructor
  · intro hx
    refine ⟨fun Δ => lower Δ (M Δ) p (x Δ), ?_⟩
    funext Δ
    change ((K).d p (p+1) (fun Δ => lower Δ (M Δ) p (x Δ)) :
      ∀ Θ, (⦋p+1⦌ ⟶ Θ) → M Θ) Δ = x Δ
    rw [family_d_read]
    have hxΔ : (alternating Δ (M Δ)).d (p+1) (p+2) (x Δ) = 0 := by
      rw [← family_d_read]
      exact congrFun hx Δ
    have h := CategoryTheory.congr_fun (contraction_succ Δ (M Δ) p) (x Δ)
    change lowerAlt Δ (M Δ) (p+1) ((alternating Δ (M Δ)).d (p+1) (p+2) (x Δ)) +
      (alternating Δ (M Δ)).d p (p+1) (lower Δ (M Δ) p (x Δ)) = x Δ at h
    rw [hxΔ, map_zero, zero_add] at h
    exact h
  · rintro ⟨y,rfl⟩
    exact CategoryTheory.congr_fun ((K).d_comp_d p (p+1) (p+2)) y

/-- Every cosimplicial module embeds in a diagram whose alternating
cochains are exact in every positive degree. -/
theorem exists_effacement :
    ∃ (Y : CosimplicialObject (ModuleCat.{u} A)) (f : X ⟶ Y), Mono f ∧
      ∀ p : ℕ, (AlgebraicTopology.AlternatingCofaceMapComplex.obj Y).ExactAt (p+1) :=
  ⟨family (fun Δ => X.obj Δ), efface X, efface_mono X, family_exact_succ (fun Δ => X.obj Δ)⟩

end
end GLCSimplexCofreeCochains
