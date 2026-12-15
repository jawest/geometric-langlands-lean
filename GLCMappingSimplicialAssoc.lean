import GLCMappingSimplicialComp
import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Associativity of simplicial mapping modules

On the tensor total, the associator identifies the two products on
each triple of degrees. Lax monoidal transport along Γ then gives the
simplicial associativity diagram.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open CochainComplex.HomComplex
open scoped TensorProduct
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations

open AlexanderWhitney TruncatedHom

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

private theorem triple_ext {K L M : ChainComplex (ModuleCat.{u} R) ℕ} {n : ℕ}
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

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (E F G H : CochainComplex A ℤ)

private abbrev pairProduct {p q n : ℕ} (e : p + q = n) :=
  summand (mappingChainObj k F G) (mappingChainObj k E F) e ≫
    (mappingChainsComp k E F G).f n

private theorem read_pair {p q n : ℕ} (e : p + q = n)
    (g : (mappingChainObj k F G).X p) (f : (mappingChainObj k E F).X q) :
    (read (linearHomComplex k E G) n).hom ((pairProduct k E F G e).hom (g ⊗ₜ[k] f)) =
      Cochain.comp ((read (linearHomComplex k E F) q).hom f)
        ((read (linearHomComplex k F G) p).hom g)
        (show -(q : ℤ) + -(p : ℤ) = -(n : ℤ) by omega) :=
  mappingChainsComp_tmul k E F G e g f

private theorem pair_assoc {p q r i j n : ℕ} (a : p + q = i) (b : i + r = n)
    (c : q + r = j) (d : p + j = n) :
    (pairProduct k F G H a ⊗ 𝟙 ((mappingChainObj k E F).X r)) ≫ pairProduct k E F H b =
      (α_ _ _ _).hom ≫ (𝟙 ((mappingChainObj k G H).X p) ⊗ pairProduct k E F G c) ≫
        pairProduct k E G H d := by
  rw [← cancel_mono (read (linearHomComplex k E H) n)]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro h g f
  change (read (linearHomComplex k E H) n).hom ((pairProduct k E F H b).hom
    ((pairProduct k F G H a).hom (h ⊗ₜ[k] g) ⊗ₜ[k] f)) =
      (read (linearHomComplex k E H) n).hom ((pairProduct k E G H d).hom
        (h ⊗ₜ[k] (pairProduct k E F G c).hom (g ⊗ₜ[k] f)))
  rw [read_pair, read_pair, read_pair, read_pair]
  exact (Cochain.comp_assoc _ _ _ _ _ (by omega)).symm

/-- Associativity on the total tensor of three good truncations. -/
theorem mappingChainsComp_assoc :
    totalTensorMap (mappingChainsComp k F G H) (𝟙 (mappingChainObj k E F)) ≫
        mappingChainsComp k E F H =
      (totalAssoc (mappingChainObj k G H) (mappingChainObj k F G)
        (mappingChainObj k E F)).hom ≫
        totalTensorMap (𝟙 (mappingChainObj k G H)) (mappingChainsComp k E F G) ≫
          mappingChainsComp k E G H := by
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
  exact pair_assoc k E F G H a e c d

open Functor.LaxMonoidal in
private theorem lax_assoc {C D : Type*} [Category C] [Category D]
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
theorem simplicialComp_assoc :
    pointwiseMap _ _ (simplicialComp k F G H) (𝟙 (mappingModule k E F)) ≫
        simplicialComp k E F H =
      (pointwiseAssoc (mappingModule k G H) (mappingModule k F G)
        (mappingModule k E F)).hom ≫
        pointwiseMap _ _ (𝟙 (mappingModule k G H)) (simplicialComp k E F G) ≫
          simplicialComp k E G H :=
  lax_assoc (Abelian.DoldKan.Γ (A := ModuleCat.{u} k))
    (X := mappingChainObj k G H) (Y := mappingChainObj k F G) (Z := mappingChainObj k E F)
    (mappingChainsComp k F G H) (mappingChainsComp k E F H)
    (mappingChainsComp k E F G) (mappingChainsComp k E G H)
    (mappingChainsComp_assoc k E F G H)

private theorem eval_assoc {k : Type u} [Field k]
    {X Y Z P Q W : SimplicialObject (ModuleCat.{u} k)}
    (a : pointwise X Y ⟶ P) (b : pointwise P Z ⟶ W)
    (c : pointwise Y Z ⟶ Q) (d : pointwise X Q ⟶ W)
    (e : pointwiseMap _ _ a (𝟙 Z) ≫ b = (pointwiseAssoc X Y Z).hom ≫
      pointwiseMap _ _ (𝟙 X) c ≫ d)
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (z : Z _⦋n⦌) :
    (b.app (op ⦋n⦌)).hom ((a.app (op ⦋n⦌)).hom (x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (d.app (op ⦋n⦌)).hom (x ⊗ₜ[k] (c.app (op ⦋n⦌)).hom (y ⊗ₜ[k] z)) :=
  congrArg (fun m => ModuleCat.Hom.hom m ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) (NatTrans.congr_app e (op ⦋n⦌))

theorem composeSimplex_assoc {n : ℕ} (h : (mappingModule k G H) _⦋n⦌)
    (g : (mappingModule k F G) _⦋n⦌) (f : (mappingModule k E F) _⦋n⦌) :
    composeSimplex k E F H (composeSimplex k F G H h g) f =
      composeSimplex k E G H h (composeSimplex k E F G g f) :=
  eval_assoc _ _ _ _ (simplicialComp_assoc k E F G H) h g f

section Bundle
variable {k' : Type u} [Field k']
local instance : BraidedCategory (SimplicialObject (ModuleCat.{u} k')) :=
  inferInstanceAs (BraidedCategory (SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} k'))

private def flipPair {X Y Z : SimplicialObject (ModuleCat.{u} k')}
    (a : pointwise X Y ⟶ Z) : pointwise Y X ⟶ Z :=
  (β_ Y X).hom ≫ a

private theorem flip_assoc {X Y Z P Q W : SimplicialObject (ModuleCat.{u} k')}
    (a : pointwise X Y ⟶ P) (b : pointwise P Z ⟶ W)
    (c : pointwise Y Z ⟶ Q) (d : pointwise X Q ⟶ W)
    (e : pointwiseMap _ _ a (𝟙 Z) ≫ b = (pointwiseAssoc X Y Z).hom ≫
      pointwiseMap _ _ (𝟙 X) c ≫ d) :
    (α_ Z Y X).inv ≫ flipPair c ▷ X ≫ flipPair d =
      Z ◁ flipPair a ≫ flipPair b := by
  rw [Iso.inv_comp_eq]
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro z y x
  exact (eval_assoc a b c d e (n := t.unop.len) x y z).symm

private theorem flip_left {X Y : SimplicialObject (ModuleCat.{u} k')}
    (i : pointwiseUnit k' ⟶ Y) (a : pointwise X Y ⟶ X)
    (e : pointwiseMap _ _ (𝟙 X) i ≫ a = (pointwiseRight X).hom) :
    (λ_ X).inv ≫ i ▷ X ≫ flipPair a = 𝟙 X := by
  rw [← cancel_epi (λ_ X).hom, Iso.hom_inv_id_assoc, Category.comp_id]
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r x
  exact congrArg (fun m => ModuleCat.Hom.hom m (x ⊗ₜ[k'] r)) (NatTrans.congr_app e t)

private theorem flip_right {X Y : SimplicialObject (ModuleCat.{u} k')}
    (i : pointwiseUnit k' ⟶ Y) (a : pointwise Y X ⟶ X)
    (e : pointwiseMap _ _ i (𝟙 X) ≫ a = (pointwiseLeft X).hom) :
    (ρ_ X).inv ≫ X ◁ i ≫ flipPair a = 𝟙 X := by
  rw [← cancel_epi (ρ_ X).hom, Iso.hom_inv_id_assoc, Category.comp_id]
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x r
  exact congrArg (fun m => ModuleCat.Hom.hom m (r ⊗ₜ[k'] x)) (NatTrans.congr_app e t)

/-- The mapping modules as a Mathlib enriched category. Mathlib lists
the earlier arrow first, so swap the two simplicial factors once. -/
def mappingEnrichment :
    EnrichedCategory (SimplicialObject (ModuleCat.{u} k)) (CochainComplex A ℤ) where
  Hom := mappingModule k
  id := simplicialId k
  comp E F G := flipPair (simplicialComp k E F G)
  id_comp E F := flip_left _ _ (simplicialComp_rightId k E F)
  comp_id E F := flip_right _ _ (simplicialComp_leftId k E F)
  assoc E F G H := flip_assoc _ _ _ _ (simplicialComp_assoc k E F G H)

end Bundle

theorem mappingEnrichment_hom :
    (mappingEnrichment (A := A) k).Hom E F = mappingModule k E F := rfl

theorem mappingEnrichment_id :
    (mappingEnrichment (A := A) k).id E = simplicialId k E := rfl

/-- On pure tensors the bundled composition is exactly the original
simplicial operation, applied in the later-arrow-first convention. -/
theorem mappingEnrichment_comp {n : ℕ}
    (f : (mappingModule k E F) _⦋n⦌) (g : (mappingModule k F G) _⦋n⦌) :
    (((mappingEnrichment (A := A) k).comp E F G).app (op ⦋n⦌)).hom (f ⊗ₜ[k] g) =
      composeSimplex k E F G g f := rfl

private theorem eval_σ {X Y Z : SimplicialObject (ModuleCat.{u} k)}
    (a : pointwise X Y ⟶ Z) {n : ℕ} (i : Fin (n+1)) (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (a.app (op ⦋n+1⦌)).hom ((X.σ i).hom x ⊗ₜ[k] (Y.σ i).hom y) =
      (Z.σ i).hom ((a.app (op ⦋n⦌)).hom (x ⊗ₜ[k] y)) :=
  congrArg (fun m => ModuleCat.Hom.hom m (x ⊗ₜ[k] y))
    (a.naturality (SimplexCategory.σ i).op)

/-- A common degeneracy passes through simplicial composition. -/
theorem composeSimplex_σ {n : ℕ} (i : Fin (n+1)) (g : (mappingModule k F G) _⦋n⦌)
    (f : (mappingModule k E F) _⦋n⦌) :
    composeSimplex k E F G (((mappingModule k F G).σ i).hom g)
      (((mappingModule k E F).σ i).hom f) =
        ((mappingModule k E G).σ i).hom (composeSimplex k E F G g f) :=
  eval_σ k (simplicialComp k E F G) i g f

/-- For an edge extended at its last vertex and a triangle extended
at its first vertex, the only surviving product is the (1,2) cut. -/
theorem composeSimplex_edgeTriangle
    (g : (mappingModule k F G) _⦋1⦌) (t : (mappingModule k E F) _⦋2⦌) :
    (simplexRead k E G 3).hom (composeSimplex k E F G
      (((mappingModule k F G).σ 2).hom (((mappingModule k F G).σ 1).hom g))
      (((mappingModule k E F).σ 0).hom t)) =
    Cochain.comp ((simplexRead k E F 2).hom t) ((simplexRead k F G 1).hom g) (by decide) := by
  let X := mappingModule k F G
  let Y := mappingModule k E F
  have hx : X.σ (1 : Fin 2) ≫ X.σ 2 ≫
      X.map (front (show 1 + 2 = 3 from rfl)).op = 𝟙 _ := by
    have hf : front (show 1 + 2 = 3 from rfl) ≫
        SimplexCategory.σ 2 ≫ SimplexCategory.σ 1 = 𝟙 _ := by
      ext u
      fin_cases u <;> rfl
    rw [← Category.assoc] at hf
    simp only [SimplicialObject.σ, ← Category.assoc, ← X.map_comp, ← op_comp,
      hf, op_id, X.map_id]
  have hy : Y.σ (0 : Fin 3) ≫ Y.map (back (show 1 + 2 = 3 from rfl)).op = 𝟙 _ := by
    have hb : back (show 1 + 2 = 3 from rfl) ≫ SimplexCategory.σ 0 = 𝟙 _ := by
      ext u
      fin_cases u <;> rfl
    simp only [SimplicialObject.σ, ← Y.map_comp, ← op_comp, hb, op_id, Y.map_id]
  have hx' : X.σ (2 : Fin 3) ≫ X.map (front (show 2 + 1 = 3 from rfl)).op = 𝟙 _ := by
    have hf : front (show 2 + 1 = 3 from rfl) ≫ SimplexCategory.σ 2 = 𝟙 _ := by
      ext u
      fin_cases u <;> rfl
    simp only [SimplicialObject.σ, ← X.map_comp, ← op_comp, hf, op_id, X.map_id]
  have hz : (X.map (front (show 2 + 1 = 3 from rfl)).op).hom
      ((X.σ 2).hom ((X.σ 1).hom g)) = (X.σ 1).hom g :=
    congrArg (fun m => ModuleCat.Hom.hom m ((X.σ 1).hom g)) hx'
  rw [composeSimplex_read, sumCuts_left, sumCuts_left, sumCuts_left, sumCuts_zero, hz,
    show back (show 0 + 3 = 3 from rfl) = 𝟙 _ by ext u; fin_cases u <;> rfl,
    show front (show 3 + 0 = 3 from rfl) = 𝟙 _ by ext u; fin_cases u <;> rfl,
    op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    ModuleCat.hom_id, ModuleCat.hom_id, LinearMap.id_apply, LinearMap.id_apply,
    simplexRead_degenerate, simplexRead_degenerate, simplexRead_degenerate,
    Cochain.zero_comp, Cochain.comp_zero, Cochain.comp_zero, add_zero, add_zero, zero_add]
  exact congrArg₂ (fun a b => Cochain.comp ((simplexRead k E F 2).hom a)
    ((simplexRead k F G 1).hom b) (by decide))
    (congrArg (fun m => ModuleCat.Hom.hom m t) hy)
    (congrArg (fun m => ModuleCat.Hom.hom m g) hx)

end GLCFoundations
