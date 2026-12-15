import GLCAlexanderWhitneyAssociativity

/-!
# Unit laws for the normalized Alexander–Whitney chain map

The pointwise unit is the constant simplicial module on the ground ring.
Its normalized complex identifies with the tensor unit in chain complexes.
The tensor unitors read off just the two endpoint cuts (0,n) and (n,0).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicTopology
open AlgebraicTopology.DoldKan
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.AlexanderWhitney

variable {R : Type u} [CommRing R]

-- Supply the curried tensor instances locally, as for the total associator.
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

variable (R)

/-- The tensor unit in the pointwise functor category. -/
abbrev pointwiseUnit : SimplicialObject (ModuleCat.{u} R) :=
  𝟙_ (SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R)

/-- The chain tensor unit, concentrated in degree zero. -/
abbrev totalUnit := HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.down ℕ)

abbrev unitZero : (totalUnit R).X 0 ≅ 𝟙_ (ModuleCat.{u} R) :=
  HomologicalComplex.singleObjXSelf _ _ _

/-- Every positive-degree simplex of the constant unit is degenerate. -/
theorem unit_isZero_succ (n : ℕ) : IsZero ((chains (pointwiseUnit R)).X (n + 1)) := by
  have h : ¬ Mono (SimplexCategory.σ (0 : Fin (n + 1))) := by
    rw [SimplexCategory.mono_iff_injective]
    intro hinj
    let i : Fin (n + 1) := 0
    apply (Fin.ne_of_lt (Fin.castSucc_lt_succ i))
    apply hinj
    change i.predAbove i.castSucc = i.predAbove i.succ
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have hz := project_degenerate (pointwiseUnit R) _ h
  change 𝟙 _ ≫ project (pointwiseUnit R) (n + 1) = 0 at hz
  rw [Category.id_comp] at hz
  rw [IsZero.iff_id_eq_zero, ← includeN_project, hz, comp_zero]

private def unitComponent : ∀ n, (chains (pointwiseUnit R)).X n ≅ (totalUnit R).X n
  | 0 => (show (chains (pointwiseUnit R)).X 0 ≅ 𝟙_ (ModuleCat.{u} R) from
      ⟨includeN (pointwiseUnit R) 0, project (pointwiseUnit R) 0, includeN_project _ _,
        by rw [project_includeN, PInfty_f_0]; rfl⟩) ≪≫ (unitZero R).symm
  | n + 1 => (unit_isZero_succ R n).iso
      (HomologicalComplex.isZero_single_obj_X _ 0 _ _ (Nat.succ_ne_zero n))

/-- Normalization of the constant simplicial unit. -/
def unitIso : chains (pointwiseUnit R) ≅ totalUnit R :=
  HomologicalComplex.Hom.isoOfComponents (unitComponent R) (by
    intro i j h
    obtain rfl : j + 1 = i := h
    exact (unit_isZero_succ R j).eq_of_src _ _)

theorem project_unitZero :
    project (pointwiseUnit R) 0 ≫ (unitIso R).hom.f 0 ≫ (unitZero R).hom =
      𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  change project (pointwiseUnit R) 0 ≫
    (includeN (pointwiseUnit R) 0 ≫ (unitZero R).inv) ≫ (unitZero R).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, project_includeN, PInfty_f_0]
  rfl

variable {R} (X : SimplicialObject (ModuleCat.{u} R))
  (K : ChainComplex (ModuleCat.{u} R) ℕ)

abbrev pointwiseLeft : pointwise (pointwiseUnit R) X ≅ X :=
  MonoidalCategoryStruct.leftUnitor (C := SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R) X

abbrev pointwiseRight : pointwise X (pointwiseUnit R) ≅ X :=
  MonoidalCategoryStruct.rightUnitor (C := SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} R) X

abbrev totalLeft : totalTensor (totalUnit R) K ≅ K := HomologicalComplex.leftUnitor K
abbrev totalRight : totalTensor K (totalUnit R) ≅ K := HomologicalComplex.rightUnitor K

/-- The left unitor evaluates the (0,n) coordinate. -/
theorem totalLeft_f (n : ℕ) :
    (totalLeft K).hom.f n = coordinate (totalUnit R) K (zero_add n) ≫
      ((unitZero R).hom ⊗ 𝟙 (K.X n)) ≫ (λ_ (K.X n)).hom := by
  have hi : (totalLeft K).inv.f n =
      (λ_ (K.X n)).inv ≫ ((unitZero R).inv ⊗ 𝟙 (K.X n)) ≫
        summand (totalUnit R) K (zero_add n) := by
    rw [tensorHom_id]
    exact HomologicalComplex.leftUnitor'_inv K n
  have he : (totalLeft K).inv.f n ≫ (totalLeft K).hom.f n = 𝟙 _ :=
    HomologicalComplex.congr_hom (totalLeft K).inv_hom_id n
  haveI : Epi ((totalLeft K).inv.f n) := by
    change Epi (((HomologicalComplex.eval _ _ n).mapIso (totalLeft K)).inv)
    infer_instance
  rw [← cancel_epi ((totalLeft K).inv.f n), he, hi, Category.assoc, Category.assoc,
    ← Category.assoc (summand _ _ _), summand_coordinate, Category.id_comp,
    ← Category.assoc ((unitZero R).inv ⊗ _), ← tensor_comp, Iso.inv_hom_id,
    Category.id_comp, tensor_id, Category.id_comp, Iso.inv_hom_id]

/-- The right unitor evaluates the (n,0) coordinate. -/
theorem totalRight_f (n : ℕ) :
    (totalRight K).hom.f n = coordinate K (totalUnit R) (add_zero n) ≫
      (𝟙 (K.X n) ⊗ (unitZero R).hom) ≫ (ρ_ (K.X n)).hom := by
  have hi : (totalRight K).inv.f n =
      (ρ_ (K.X n)).inv ≫ (𝟙 (K.X n) ⊗ (unitZero R).inv) ≫
        summand K (totalUnit R) (add_zero n) := by
    rw [id_tensorHom]
    exact HomologicalComplex.rightUnitor'_inv K n
  have he : (totalRight K).inv.f n ≫ (totalRight K).hom.f n = 𝟙 _ :=
    HomologicalComplex.congr_hom (totalRight K).inv_hom_id n
  haveI : Epi ((totalRight K).inv.f n) := by
    change Epi (((HomologicalComplex.eval _ _ n).mapIso (totalRight K)).inv)
    infer_instance
  rw [← cancel_epi ((totalRight K).inv.f n), he, hi, Category.assoc, Category.assoc,
    ← Category.assoc (summand _ _ _), summand_coordinate, Category.id_comp,
    ← Category.assoc (_ ⊗ (unitZero R).inv), ← tensor_comp, Iso.inv_hom_id,
    Category.id_comp, tensor_id, Category.id_comp, Iso.inv_hom_id]

/-- Left unit compatibility for the normalized Alexander–Whitney chain map. -/
theorem chainMap_leftUnit :
    chainMap (pointwiseUnit R) X ≫ totalTensorMap (unitIso R).hom (𝟙 (chains X)) ≫
        (totalLeft (chains X)).hom =
      (normalizedMooreComplex _).map (pointwiseLeft X).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  haveI : IsSplitEpi (project (pointwise (pointwiseUnit R) X) n) :=
    ⟨⟨_, includeN_project _ n⟩⟩
  have h : back (zero_add n) = 𝟙 _ := by ext x; rfl
  rw [← cancel_epi (project (pointwise (pointwiseUnit R) X) n), ← project_naturality,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, totalLeft_f,
    reassoc_of% coordinate_naturality, reassoc_of% chainMap_coordinate,
    ← Category.assoc, factorization, projectedCut, h, op_id, X.map_id, Category.id_comp,
    HomologicalComplex.id_f, ← Category.assoc, ← tensor_comp,
    ← Category.assoc, ← tensor_comp, Category.comp_id, Category.comp_id]
  change (((𝟙 _ ≫ project (pointwiseUnit R) 0) ≫ (unitIso R).hom.f 0) ≫
      (unitZero R).hom ⊗ project X n) ≫ (λ_ _).hom = (λ_ (X _⦋n⦌)).hom ≫ project X n
  rw [Category.id_comp, Category.assoc, project_unitZero]
  erw [id_tensorHom, leftUnitor_naturality]

/-- Right unit compatibility for the normalized Alexander–Whitney chain map. -/
theorem chainMap_rightUnit :
    chainMap X (pointwiseUnit R) ≫ totalTensorMap (𝟙 (chains X)) (unitIso R).hom ≫
        (totalRight (chains X)).hom =
      (normalizedMooreComplex _).map (pointwiseRight X).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  haveI : IsSplitEpi (project (pointwise X (pointwiseUnit R)) n) :=
    ⟨⟨_, includeN_project _ n⟩⟩
  have h : front (add_zero n) = 𝟙 _ := by ext x; rfl
  rw [← cancel_epi (project (pointwise X (pointwiseUnit R)) n), ← project_naturality,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, totalRight_f,
    reassoc_of% coordinate_naturality, reassoc_of% chainMap_coordinate,
    ← Category.assoc, factorization, projectedCut, h, op_id, X.map_id, Category.id_comp,
    HomologicalComplex.id_f, ← Category.assoc, ← tensor_comp,
    ← Category.assoc, ← tensor_comp, Category.comp_id, Category.comp_id]
  change (project X n ⊗ ((𝟙 _ ≫ project (pointwiseUnit R) 0) ≫ (unitIso R).hom.f 0) ≫
      (unitZero R).hom) ≫ (ρ_ _).hom = (ρ_ (X _⦋n⦌)).hom ≫ project X n
  rw [Category.id_comp, Category.assoc, project_unitZero]
  erw [tensorHom_id, rightUnitor_naturality]

open scoped TensorProduct

/-- Evaluate a normalized morphism on the projection of a pure tensor. -/
theorem map_normalizedPair {Y Z : SimplicialObject (ModuleCat.{u} R)}
    (f : pointwise X Y ⟶ Z) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (((normalizedMooreComplex _).map f).f n).hom (normalizedPair X Y x y) =
      (project Z n).hom ((f.app (op ⦋n⦌)).hom (x ⊗ₜ[R] y)) :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[R] y)) (project_naturality _ f n).symm

/-- On the left a constant simplex acts by scalar multiplication in every degree. -/
theorem leftUnit_pair {n : ℕ} (a : R) (x : X _⦋n⦌) :
    (((normalizedMooreComplex _).map (pointwiseLeft X).hom).f n).hom
      (normalizedPair (pointwiseUnit R) X a x) = a • (project X n).hom x := by
  rw [map_normalizedPair, ← map_smul]
  exact congrArg (fun z => (project X n).hom z)
    (ModuleCat.MonoidalCategory.leftUnitor_hom_apply a x)

/-- On the right a constant simplex also acts by scalar multiplication. -/
theorem rightUnit_pair {n : ℕ} (x : X _⦋n⦌) (a : R) :
    (((normalizedMooreComplex _).map (pointwiseRight X).hom).f n).hom
      (normalizedPair X (pointwiseUnit R) x a) = a • (project X n).hom x := by
  rw [map_normalizedPair, ← map_smul]
  exact congrArg (fun z => (project X n).hom z)
    (ModuleCat.MonoidalCategory.rightUnitor_hom_apply x a)

end GLCFoundations.AlexanderWhitney
