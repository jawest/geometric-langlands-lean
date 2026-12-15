import GLCAlexanderWhitneyTensor

/-!
# The signed differential identity for normalized Alexander–Whitney components

First apply the alternating face identity to the tensor of the two
restriction maps. Then project both targets to their Moore complexes
and restrict the source along the Moore inclusion.
-/

open CategoryTheory Simplicial MonoidalCategory MonoidalPreadditive Preadditive
open AlgebraicTopology AlgebraicTopology.DoldKan
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.AlexanderWhitney

variable {R : Type u} [CommRing R]

private theorem zsmul_tensor {A B C D : ModuleCat.{u} R}
    (r : ℤ) (f : A ⟶ B) (g : C ⟶ D) : (r • f) ⊗ g = r • (f ⊗ g) :=
  map_zsmul (show (A ⟶ B) →+ (A ⊗ C ⟶ B ⊗ D) from
    ⟨⟨fun a => a ⊗ g, zero_tensor g⟩, fun a b => add_tensor a b g⟩) r f

private theorem tensor_zsmul {A B C D : ModuleCat.{u} R}
    (r : ℤ) (f : A ⟶ B) (g : C ⟶ D) : f ⊗ (r • g) = r • (f ⊗ g) :=
  map_zsmul (show (C ⟶ D) →+ (A ⊗ C ⟶ B ⊗ D) from
    ⟨⟨fun b => f ⊗ b, tensor_zero f⟩, fun a b => tensor_add f a b⟩) r g

variable (X Y : SimplicialObject (ModuleCat.{u} R)) {p q n : ℕ}

/-- The unnormalized component, acting on the alternating face complexes. -/
def alternatingCut (h : p + q = n) :
    (pointwise X Y) _⦋n⦌ ⟶ tensorObj (X _⦋p⦌) (Y _⦋q⦌) :=
  X.map (front h).op ⊗ Y.map (back h).op

private theorem pointwise_face (i : Fin (n + 2)) :
    (pointwise X Y).δ i = X.δ i ⊗ Y.δ i := rfl

/-- Alternating source faces give the sum of the front and back differentials.
The back differential has the sign determined by the front degree. -/
theorem alternatingCut_d (h : p + q = n) :
    AlternatingFaceMapComplex.objD (pointwise X Y) n ≫ alternatingCut X Y h =
      alternatingCut X Y (left h) ≫ (AlternatingFaceMapComplex.objD X p ⊗ 𝟙 (Y _⦋q⦌)) +
      (-1 : ℤ) ^ p • (alternatingCut X Y (right h) ≫
        (𝟙 (X _⦋p⦌) ⊗ AlternatingFaceMapComplex.objD Y q)) := by
  have e := alternating_faces h (fun a b => X.map a.op ⊗ Y.map b.op)
  simp only [AlternatingFaceMapComplex.objD, alternatingCut, sum_comp, zsmul_comp,
    pointwise_face, sum_tensor, tensor_sum, zsmul_tensor, tensor_zsmul, comp_sum, comp_zsmul,
    Finset.smul_sum, smul_smul, ← tensor_comp, Category.comp_id]
  simp only [op_comp, X.map_comp, Y.map_comp, pow_add] at e
  exact e

theorem alternatingCut_project (h : p + q = n) :
    alternatingCut X Y h ≫ (project X p ⊗ project Y q) = projectedCut X Y h := by
  rw [alternatingCut, ← tensor_comp]
  rfl

theorem project_d (n : ℕ) :
    AlternatingFaceMapComplex.objD X n ≫ project X n =
      project X (n + 1) ≫ (chains X).d (n + 1) n := by
  rw [← alternatingFaceMapComplex_obj_d]
  exact ((PInftyToNormalizedMooreComplex X).comm (n + 1) n).symm

theorem includeN_d (n : ℕ) :
    includeN X (n + 1) ≫ AlternatingFaceMapComplex.objD X n =
      (chains X).d (n + 1) n ≫ includeN X n := by
  rw [← alternatingFaceMapComplex_obj_d]
  exact (inclusionOfMooreComplexMap X).comm (n + 1) n

/-- The same identity after normalizing both targets. -/
theorem projectedCut_d (h : p + q = n) :
    AlternatingFaceMapComplex.objD (pointwise X Y) n ≫ projectedCut X Y h =
      projectedCut X Y (left h) ≫ ((chains X).d (p + 1) p ⊗ 𝟙 ((chains Y).X q)) +
      (-1 : ℤ) ^ p • (projectedCut X Y (right h) ≫
        (𝟙 ((chains X).X p) ⊗ (chains Y).d (q + 1) q)) := by
  rw [← alternatingCut_project, ← Category.assoc, alternatingCut_d, add_comp, zsmul_comp,
    ← alternatingCut_project, ← alternatingCut_project]
  simp only [Category.assoc, ← tensor_comp, Category.id_comp, Category.comp_id, project_d]

/-- The Alexander–Whitney differential identity in bidegree (p,q), entirely
on normalized Moore chains of simplicial modules. -/
theorem normalizedCut_d (h : p + q = n) :
    (chains (pointwise X Y)).d (n + 1) n ≫ normalizedCut X Y h =
      normalizedCut X Y (left h) ≫ ((chains X).d (p + 1) p ⊗ 𝟙 ((chains Y).X q)) +
      (-1 : ℤ) ^ p • (normalizedCut X Y (right h) ≫
        (𝟙 ((chains X).X p) ⊗ (chains Y).d (q + 1) q)) := by
  rw [normalizedCut, ← Category.assoc, ← includeN_d, Category.assoc, projectedCut_d,
    comp_add, comp_zsmul, normalizedCut, normalizedCut, Category.assoc, Category.assoc]

open scoped TensorProduct in
/-- In bidegree (1,0), opposite degeneracies isolate the negative
back differential. The (2,0) component vanishes on the first degeneracy. -/
theorem normalizedCut_mixed_boundary (x : (chains X).X 1) (y : (chains Y).X 1) :
    ((chains (pointwise X Y)).d 2 1 ≫ normalizedCut X Y (show 1 + 0 = 1 from rfl)).hom
      (normalizedPair X Y ((X.σ 1).hom ((includeN X 1).hom x))
        ((Y.σ 0).hom ((includeN Y 1).hom y))) =
          -(x ⊗ₜ[R] ((chains Y).d 1 0).hom y) := by
  have hf : front (show 2 + 0 = 2 from rfl) = 𝟙 _ := by ext i; rfl
  have hs : X.σ (1 : Fin 2) ≫ project X 2 = 0 := by
    apply project_degenerate X (SimplexCategory.σ (1 : Fin 2))
    rw [SimplexCategory.mono_iff_injective]
    intro hinj
    exact (by decide : (1 : Fin 3) ≠ 2) (hinj (by rfl))
  have hz (a : X _⦋1⦌) : (project X 2).hom ((X.σ 1).hom a) = 0 :=
    congrArg (fun f => ModuleCat.Hom.hom f a) hs
  rw [normalizedCut_d, pow_one, neg_one_zsmul, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, normalizedCut_mixed, normalizedCut_pair,
    hf, op_id, X.map_id, ModuleCat.hom_id, LinearMap.id_apply, hz,
    TensorProduct.zero_tmul, map_zero, zero_add]
  rfl

end GLCFoundations.AlexanderWhitney
