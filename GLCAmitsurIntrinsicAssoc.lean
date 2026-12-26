import GLCAmitsurIntrinsicLaw

/-! Associativity on all tridegrees followed by the lax monoidal Γ
associator. Generalized from GLCMappingSimplicialAssoc. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom

section
variable {R : Type u} [CommRing R]
local instance : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by
    intro A B f g
    apply NatTrans.ext
    funext Z
    exact MonoidalPreadditive.add_whiskerRight f g

local instance (A : ModuleCat.{u} R) :
    ((curriedTensor (ModuleCat R)).obj A).Additive :=
  inferInstanceAs (tensorLeft A).Additive

open Limits

local instance (A : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{0,0} ((curriedTensor (ModuleCat R)).obj A) :=
  inferInstanceAs (PreservesColimitsOfSize.{0,0} (tensorLeft A))

local instance (A : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{0,0} ((curriedTensor (ModuleCat R)).flip.obj A) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A)

theorem triple_ext {K L M : ChainComplex (ModuleCat.{u} R) ℕ} {n : ℕ}
    {B : ModuleCat.{u} R} {f g : (totalTensor (totalTensor K L) M).X n ⟶ B}
    (h : ∀ (p q r : ℕ) (e : p + q + r = n),
      (summand K L (show p + q = p + q from rfl) ⊗ 𝟙 (M.X r)) ≫
          summand (totalTensor K L) M e ≫ f =
        (summand K L (show p + q = p + q from rfl) ⊗ 𝟙 (M.X r)) ≫
          summand (totalTensor K L) M e ≫ g) : f = g := by
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r e
  specialize h p q r e
  rw [tensorHom_id, ← Category.assoc, ← Category.assoc] at h
  exact h

end

variable {k : Type u} [CommRing k] {X : Type v} (C : DgModel.{u,u,v} k X) (E F G H : X)

abbrev pairProduct {p q n : ℕ} (e : p + q = n) :=
  summand (obj C F G) (obj C E F) e ≫
    (TruncatedHom.comp C E F G).f n

theorem read_pair {p q n : ℕ} (e : p + q = n)
    (g : (obj C F G).X p) (f : (obj C E F).X q) :
    (read (C.hom E G) n).hom ((pairProduct C E F G e).hom (g ⊗ₜ[k] f)) =
      C.comp (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega)
        ((read (C.hom E F) q).hom f) ((read (C.hom F G) p).hom g) :=
  degree_tmul C E F G e g f

theorem pair_assoc {p q r i j n : ℕ} (a : p + q = i) (b : i + r = n)
    (c : q + r = j) (d : p + j = n) :
    (pairProduct C F G H a ⊗ 𝟙 ((obj C E F).X r)) ≫ pairProduct C E F H b =
      (α_ _ _ _).hom ≫ (𝟙 ((obj C G H).X p) ⊗ pairProduct C E F G c) ≫
        pairProduct C E G H d := by
  rw [← cancel_mono (read (C.hom E H) n)]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro h g f
  change (read (C.hom E H) n).hom ((pairProduct C E F H b).hom
    ((pairProduct C F G H a).hom (h ⊗ₜ[k] g) ⊗ₜ[k] f)) =
      (read (C.hom E H) n).hom ((pairProduct C E G H d).hom
        (h ⊗ₜ[k] (pairProduct C E F G c).hom (g ⊗ₜ[k] f)))
  rw [read_pair, read_pair, read_pair, read_pair]
  exact (C.assoc _ _ _ _ _ (by omega)).symm

/-- Associativity on the total tensor of three good truncations. -/
theorem chains_assoc :
    totalTensorMap (TruncatedHom.comp C F G H) (𝟙 (obj C E F)) ≫
        TruncatedHom.comp C E F H =
      (totalAssoc (obj C G H) (obj C F G)
        (obj C E F)).hom ≫
        totalTensorMap (𝟙 (obj C G H)) (TruncatedHom.comp C E F G) ≫
          TruncatedHom.comp C E G H := by
  ext n : 1
  simp only [HomologicalComplex.comp_f]
  apply triple_ext
  intro p q r e
  have a : p + q = p + q := rfl
  have c : q + r = q + r := rfl
  have d : p + (q + r) = n := by omega
  rw [reassoc_of% summand_assoc _ _ _ a e c d,
    reassoc_of% summand_naturality, reassoc_of% summand_naturality,
    HomologicalComplex.id_f, HomologicalComplex.id_f,
    ← Category.assoc, ← tensor_comp, Category.id_comp,
    ← Category.assoc (𝟙 _ ⊗ _), ← tensor_comp, Category.id_comp]
  exact pair_assoc C E F G H a e c d

open Functor.LaxMonoidal in
theorem lax_assoc {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (T : C ⥤ D) [T.LaxMonoidal]
    {X Y Z P Q W : C} (a : X ⊗ Y ⟶ P) (b : P ⊗ Z ⟶ W)
    (c : Y ⊗ Z ⟶ Q) (d : X ⊗ Q ⟶ W)
    (e : (a ⊗ 𝟙 Z) ≫ b = (α_ X Y Z).hom ≫ (𝟙 X ⊗ c) ≫ d) :
    ((μ T X Y ≫ T.map a) ⊗ 𝟙 (T.obj Z)) ≫ μ T P Z ≫ T.map b =
      (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫
        (𝟙 (T.obj X) ⊗ (μ T Y Z ≫ T.map c)) ≫ μ T X Q ≫ T.map d := by
  rw [tensorHom_id, id_tensorHom] at e
  rw [tensorHom_id, id_tensorHom, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc _ _ (μ T X Q ≫ _),
    μ_natural_left_assoc, μ_natural_right_assoc, ← T.map_comp, ← T.map_comp, e,
    T.map_comp, ← associativity_assoc]

/-- Associativity of the actual simplicial morphisms, with the later
arrows first and the pointwise tensor associator on the right. -/
theorem compose_assoc :
    pointwiseMap _ _ (compose C F G H) (𝟙 (space C E F)) ≫
        compose C E F H =
      (pointwiseAssoc (space C G H) (space C F G)
        (space C E F)).hom ≫
        pointwiseMap _ _ (𝟙 (space C G H)) (compose C E F G) ≫
          compose C E G H :=
  lax_assoc (Abelian.DoldKan.Γ (A := ModuleCat.{u} k))
    (X := obj C G H) (Y := obj C F G) (Z := obj C E F)
    (TruncatedHom.comp C F G H) (TruncatedHom.comp C E F H)
    (TruncatedHom.comp C E F G) (TruncatedHom.comp C E G H)
    (chains_assoc C E F G H)


end GLCAmitsurIntrinsic
