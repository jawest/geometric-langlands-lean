import GLCDgSourceCone
import GLCMappingHOne
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor

/-!
# Exactness for shifted homotopy classes out of a cone

For a fixed target K, take degree-zero homology of the cone triangle
of precomposition and its first two rotations. Signed source coordinates
identify the middle term with maps out of the source cone into K[1].
Replacing K by any shift gives consecutive terms in every degree.
-/

open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex
open CochainComplex CochainComplex.HomComplex ComplexShape

set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations

variable {k : Type u} [Field k]

private theorem transferExact {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup A'] [Module k A'] [AddCommGroup B'] [Module k B'] [AddCommGroup C'] [Module k C']
    (a : A ≃ₗ[k] A') (b : B ≃ₗ[k] B') (c : C ≃ₗ[k] C')
    {f : A → B} {g : B → C} {f' : A' → B'} {g' : B' → C'}
    (h : Function.Exact f g) (hf : ∀ x, b (f x) = f' (a x))
    (hg : ∀ x, c (g x) = g' (b x)) : Function.Exact f' g' := by
  intro y
  obtain ⟨x, rfl⟩ := b.surjective y
  rw [← hg, map_eq_zero_iff _ c.injective, h x]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨a z, (hf z).symm⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := a.surjective w
    exact ⟨z, b.injective ((hf z).trans hw)⟩

section Triangle

local notation "Qm" => HomotopyCategory.quotient (ModuleCat k) (up ℤ)

private theorem rotateDist (T : Triangle (CochainComplex (ModuleCat.{u} k) ℤ))
    (h : (Qm).mapTriangle.obj T ∈ distTriang _) :
    (Qm).mapTriangle.obj T.rotate ∈ distTriang _ :=
  isomorphic_distinguished _ (rot_of_distTriang _ h) _ ((Qm).mapTriangleRotateIso.app T).symm

private theorem homologyPairExact (T : Triangle (CochainComplex (ModuleCat.{u} k) ℤ))
    (h : (Qm).mapTriangle.obj T ∈ distTriang _) (n : ℤ) :
    Function.Exact (homologyMap T.mor₁ n).hom (homologyMap T.mor₂ n).hom := by
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} k) (up ℤ) n
  let e := HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} k) (up ℤ) n
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (H.map_distinguished_exact _ h)
  refine transferExact (e.app T.obj₁).toLinearEquiv (e.app T.obj₂).toLinearEquiv
    (e.app T.obj₃).toLinearEquiv ex ?_ ?_
  · intro x
    exact congrArg (fun f => f.hom x) (e.hom.naturality T.mor₁)
  · intro x
    exact congrArg (fun f => f.hom x) (e.hom.naturality T.mor₂)

private theorem conePairs {X Y : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y) :
    Function.Exact (homologyMap f 0).hom (homologyMap (mappingCone.inr f) 0).hom ∧
    Function.Exact (homologyMap (mappingCone.inr f) 0).hom
      (homologyMap (mappingCone.triangle f).mor₃ 0).hom ∧
    Function.Exact (homologyMap (mappingCone.triangle f).mor₃ 0).hom
      (homologyMap (-f⟦(1 : ℤ)⟧') 0).hom := by
  let T := mappingCone.triangle f
  have h := HomotopyCategory.mappingCone_triangleh_distinguished f
  have h' := rotateDist T h
  exact ⟨homologyPairExact T h 0, homologyPairExact T.rotate h' 0,
    homologyPairExact T.rotate.rotate (rotateDist _ h') 0⟩

end Triangle

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {F G : CochainComplex A ℤ}
  (K : CochainComplex A ℤ) (φ : F ⟶ G)

local notation "Q" => HomotopyCategory.quotient A (up ℤ)
local notation "P" => precompose (R := k) (G := K) φ

/-- Degree-zero cohomology of the full mapping complex as homotopy classes. -/
def linearHomHZeroEquiv (X : CochainComplex A ℤ) :
    (linearHomComplex k X K).homology 0 ≃ₗ[k] ((Q).obj X ⟶ (Q).obj K) :=
  (simplicialMappingHomologyIso k X K 0).symm.toLinearEquiv.trans
    (normalizedHomotopyEquiv k X K)

theorem linearHomHZeroEquiv_precompose (x : (linearHomComplex k G K).homology 0) :
    linearHomHZeroEquiv k K F ((homologyMap P 0).hom x) =
      (Q).map φ ≫ linearHomHZeroEquiv k K G x := by
  have h := simplicialMappingHomologyIso_naturality k φ (𝟙 K) 0
  rw [postcompose_id, Category.comp_id] at h
  have hv : homologyMap P 0 ≫ (simplicialMappingHomologyIso k F K 0).inv =
      (simplicialMappingHomologyIso k G K 0).inv ≫
        homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (φ.op, 𝟙 K))) 0 := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h.symm
  let y := (simplicialMappingHomologyIso k G K 0).symm.toLinearEquiv x
  have hy : (simplicialMappingHomologyIso k F K 0).symm.toLinearEquiv
      ((homologyMap P 0).hom x) =
      (homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (φ.op, 𝟙 K))) 0).hom y :=
    congrArg (fun f => f.hom x) hv
  change normalizedHomotopyEquiv k F K
      ((simplicialMappingHomologyIso k F K 0).symm.toLinearEquiv _) =
    (Q).map φ ≫ normalizedHomotopyEquiv k G K y
  rw [hy, normalizedHomotopyEquiv_naturality]
  rw [(Q).map_id K, Category.comp_id]

local notation "H₀" => homologyFunctor (ModuleCat k) (up ℤ) 0

private def shiftedClasses (X : CochainComplex A ℤ) :
    ((linearHomComplex k X K)⟦(1 : ℤ)⟧).homology 0 ≃ₗ[k] ((Q).obj X ⟶ (Q).obj (K⟦(1 : ℤ)⟧)) :=
  ((H₀).mapIso (linearHomTargetShiftIso k X K 1)).toLinearEquiv.trans
    (linearHomHZeroEquiv k (K⟦(1 : ℤ)⟧) X)

private theorem shiftedClasses_precompose (x : ((linearHomComplex k G K)⟦(1 : ℤ)⟧).homology 0) :
    shiftedClasses k K F ((homologyMap ((P)⟦(1 : ℤ)⟧') 0).hom x) =
      (Q).map φ ≫ shiftedClasses k K G x := by
  have h := congrArg (fun f => ModuleCat.Hom.hom (homologyMap f 0) x)
    (linearHomTargetShiftIso_naturality_source k G K φ 1)
  simp only [homologyMap_comp, ModuleCat.comp_apply] at h
  change linearHomHZeroEquiv k (K⟦(1 : ℤ)⟧) F
      ((homologyMap (linearHomTargetShiftIso k F K 1).hom 0).hom
        ((homologyMap ((P)⟦(1 : ℤ)⟧') 0).hom x)) = _
  rw [h, linearHomHZeroEquiv_precompose]
  rfl

variable [HasHomotopyCofiber φ]

private def coneClasses :
    (mappingCone P).homology 0 ≃ₗ[k] ((Q).obj (mappingCone φ) ⟶ (Q).obj (K⟦(1 : ℤ)⟧)) :=
  ((H₀).mapIso (linearHomSourceConeSuspIso k K φ).symm).toLinearEquiv.trans
    (shiftedClasses k K (mappingCone φ))

/-- The connecting map is induced by inclusion into the cone of
precomposition, transported through the signed source comparison. -/
def sourceConeBoundary :
    ((Q).obj F ⟶ (Q).obj K) →ₗ[k] ((Q).obj (mappingCone φ) ⟶ (Q).obj (K⟦(1 : ℤ)⟧)) :=
  (coneClasses k K φ).toLinearMap.comp
    ((homologyMap (mappingCone.inr P) 0).hom.comp (linearHomHZeroEquiv k K F).symm.toLinearMap)

private theorem boundary_apply (x : (linearHomComplex k F K).homology 0) :
    coneClasses k K φ ((homologyMap (mappingCone.inr P) 0).hom x) =
      sourceConeBoundary k K φ (linearHomHZeroEquiv k K F x) := by
  simp only [sourceConeBoundary, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

-- The third map of the cone triangle and the next map after rotation
-- both carry a minus sign. Negating just the intervening identification
-- makes both arrows ordinary precomposition on homotopy classes.
private def negShiftedClasses (X : CochainComplex A ℤ) :=
  (shiftedClasses k K X).trans (LinearEquiv.neg k)

private theorem restriction_apply (x : (mappingCone P).homology 0) :
    negShiftedClasses k K G ((homologyMap (mappingCone.triangle P).mor₃ 0).hom x) =
      (Q).map (mappingCone.inr φ) ≫ coneClasses k K φ x := by
  have h := linearHomSourceConeSuspIso_triangle k K φ
  rw [← Iso.eq_inv_comp] at h
  rw [h, Preadditive.comp_neg, homologyMap_neg, homologyMap_comp]
  let y := (homologyMap (linearHomSourceConeSuspIso k K φ).inv 0).hom x
  change -(shiftedClasses k K G (-((homologyMap
    ((precompose (R := k) (G := K) (mappingCone.inr φ))⟦(1 : ℤ)⟧') 0).hom y))) = _
  rw [map_neg, neg_neg, shiftedClasses_precompose]
  rfl

omit [HasHomotopyCofiber φ] in
private theorem rotation_apply (x : ((linearHomComplex k G K)⟦(1 : ℤ)⟧).homology 0) :
    shiftedClasses k K F ((homologyMap (-((P)⟦(1 : ℤ)⟧')) 0).hom x) =
      (Q).map φ ≫ negShiftedClasses k K G x := by
  rw [homologyMap_neg]
  change shiftedClasses k K F (-((homologyMap ((P)⟦(1 : ℤ)⟧') 0).hom x)) =
    (Q).map φ ≫ (-(shiftedClasses k K G x))
  rw [map_neg, shiftedClasses_precompose, Preadditive.comp_neg]

/-- The five consecutive terms [G,K] → [F,K] → [Cone φ,K[1]] →
[G,K[1]] → [F,K[1]] are exact at all three interior terms.
The brackets denote actual morphisms in the homotopy category. -/
theorem sourceConeHomotopy_exact :
    Function.Exact (fun x : (Q).obj G ⟶ (Q).obj K => (Q).map φ ≫ x)
      (sourceConeBoundary k K φ) ∧
    Function.Exact (sourceConeBoundary k K φ)
      (fun x => (Q).map (mappingCone.inr φ) ≫ x) ∧
    Function.Exact (fun x : (Q).obj (mappingCone φ) ⟶ (Q).obj (K⟦(1 : ℤ)⟧) =>
      (Q).map (mappingCone.inr φ) ≫ x) (fun x => (Q).map φ ≫ x) := by
  obtain ⟨h₁, h₂, h₃⟩ := conePairs P
  refine ⟨?_, ?_, ?_⟩
  · exact transferExact (linearHomHZeroEquiv k K G) (linearHomHZeroEquiv k K F)
      (coneClasses k K φ) h₁ (linearHomHZeroEquiv_precompose k K φ) (boundary_apply k K φ)
  · exact transferExact (linearHomHZeroEquiv k K F) (coneClasses k K φ)
      (negShiftedClasses k K G) h₂ (boundary_apply k K φ) (restriction_apply k K φ)
  · exact transferExact (coneClasses k K φ) (negShiftedClasses k K G)
      (shiftedClasses k K F) h₃ (restriction_apply k K φ) (rotation_apply k K φ)

end GLCFoundations
