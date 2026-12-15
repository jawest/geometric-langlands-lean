import GLCDgSourceCone
import GLCMappingActions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor

/-!
# Exactness for shifted homotopy classes out of a cone

For a fixed target K, take degree-zero homology of the cone triangle
of precomposition and its first two rotations. Signed source coordinates
identify the middle term with maps out of the source cone into K[1].
Replacing K by any shift gives consecutive terms in every degree.
The boundary is natural in the target. With binary biproducts it is
minus the standard triangle map followed by the shifted input.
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

section Boundary

section Representatives

variable {E H : CochainComplex A ℤ} (g : linearHomComplex k F G ⟶ linearHomComplex k E H)

private theorem normalization_square :
    ∃ f : mappingModule k F G ⟶ mappingModule k E H,
      Abelian.DoldKan.N.map f ≫ ((simplicialMappingNormalization k).app
        (Opposite.op E, H)).hom =
      ((simplicialMappingNormalization k).app (Opposite.op F, G)).hom ≫
        truncLE'Map g embeddingDownNat := by
  let D := Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)
  let u := (simplicialMappingNormalization k).app (Opposite.op F, G)
  let v := (simplicialMappingNormalization k).app (Opposite.op E, H)
  obtain ⟨f, hf⟩ := D.functor.map_surjective (X := mappingModule k F G)
    (Y := mappingModule k E H) (u.hom ≫ truncLE'Map g embeddingDownNat ≫ v.inv)
  refine ⟨f, ?_⟩
  change D.functor.map f ≫ v.hom = u.hom ≫ truncLE'Map g embeddingDownNat
  rw [hf, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem comparison_square (f : mappingModule k F G ⟶ mappingModule k E H)
    (h : Abelian.DoldKan.N.map f ≫ ((simplicialMappingNormalization k).app
        (Opposite.op E, H)).hom =
      ((simplicialMappingNormalization k).app (Opposite.op F, G)).hom ≫
        truncLE'Map g embeddingDownNat) :
    homologyMap (Abelian.DoldKan.N.map f) 0 ≫ (simplicialMappingHomologyIso k E H 0).hom =
      (simplicialMappingHomologyIso k F G 0).hom ≫ homologyMap g 0 := by
  let u := (simplicialMappingNormalization k).app (Opposite.op F, G)
  let v := (simplicialMappingNormalization k).app (Opposite.op E, H)
  change homologyMap (Abelian.DoldKan.N.map f) 0 ≫ homologyMap v.hom 0 ≫
      (goodTruncationHomologyIso (linearHomComplex k E H) 0).hom =
    (homologyMap u.hom 0 ≫ (goodTruncationHomologyIso (linearHomComplex k F G) 0).hom) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, h, homologyMap_comp, Category.assoc,
    goodTruncationHomologyIso_naturality, Category.assoc]
  rfl

private theorem normalized_map (f : mappingModule k F G ⟶ mappingModule k E H)
    (h : Abelian.DoldKan.N.map f ≫ ((simplicialMappingNormalization k).app
        (Opposite.op E, H)).hom =
      ((simplicialMappingNormalization k).app (Opposite.op F, G)).hom ≫
        truncLE'Map g embeddingDownNat)
    (a : F ⟶ G) (b : E ⟶ H)
    (hab : (g.f 0).hom (Cochain.ofHom a) = Cochain.ofHom b) :
    normalizedHomotopyEquiv k E H ((homologyMap (Abelian.DoldKan.N.map f) 0).hom
      ((normalizedHomotopyEquiv k F G).symm ((Q).map a))) = (Q).map b := by
  obtain ⟨x, rfl⟩ := (vertexHomEquiv k F G).surjective a
  have hb := Cochain.ofHom_injective ((vertexHomEquiv_of_chainMap k g f h x).trans hab)
  rw [← normalizedHomotopyEquiv_vertex, LinearEquiv.symm_apply_apply,
    Moore.vertexClass_naturality, normalizedHomotopyEquiv_vertex, hb]

private theorem transport_square {X X' Y Y' : ModuleCat.{u} k}
    (u : X ≅ X') (v : Y ≅ Y') (p : X ⟶ Y) (q : X' ⟶ Y')
    (h : p ≫ v.hom = u.hom ≫ q) (x : X) :
    v.symm.toLinearEquiv (q.hom (u.symm.toLinearEquiv.symm x)) = p.hom x := by
  have e : u.hom ≫ q ≫ v.inv = p := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg (fun m => m.hom x) e

/-- On H⁰ a chain map between full mapping complexes sends the class of
a representative to the class of its degree-zero image. -/
theorem linearHomHZeroEquiv_map (a : F ⟶ G) (b : E ⟶ H)
    (hab : (g.f 0).hom (Cochain.ofHom a) = Cochain.ofHom b) :
    linearHomHZeroEquiv k H E ((homologyMap g 0).hom
      ((linearHomHZeroEquiv k G F).symm ((Q).map a))) = (Q).map b := by
  obtain ⟨f, h⟩ := normalization_square k g
  have q := transport_square k (simplicialMappingHomologyIso k F G 0)
    (simplicialMappingHomologyIso k E H 0) (homologyMap (Abelian.DoldKan.N.map f) 0)
    (homologyMap g 0) (comparison_square k g f h) ((normalizedHomotopyEquiv k F G).symm ((Q).map a))
  exact (congrArg (normalizedHomotopyEquiv k E H) q).trans (normalized_map k g f h a b hab)

end Representatives

/-- The positive first projection to the suspended source. -/
private def coneProjection : mappingCone φ ⟶ F⟦(1 : ℤ)⟧ :=
  Cocycle.homOf ((mappingCone.fst φ).rightShift 1 0 (zero_add 1))

private def coneBoundaryChain :
    linearHomComplex k F K ⟶ linearHomComplex k (mappingCone φ) (K⟦(1 : ℤ)⟧) :=
  mappingCone.inr P ≫ (linearHomSourceConeSuspIso k K φ).inv ≫
    (linearHomTargetShiftIso k (mappingCone φ) K 1).hom

private theorem coneBoundaryChain_apply (a : F ⟶ K) :
    ((coneBoundaryChain k K φ).f 0).hom (Cochain.ofHom a) =
      Cochain.ofHom (coneProjection φ ≫ a⟦(1 : ℤ)⟧') := by
  have hc : moduleConeCoords k P 0 (((mappingCone.inr P).f 0).hom (Cochain.ofHom a)) =
      (0, Cochain.ofHom a) := by
    apply (moduleConeCoords k P 0).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change _ = ((mappingCone.inl P).v 1 0 (by decide)).hom 0 +
      ((mappingCone.inr P).f 0).hom (Cochain.ofHom a)
    rw [map_zero, zero_add]
  change ((linearHomSourceConeCoords k K φ 0).symm
    (moduleConeCoords k P 0 (((mappingCone.inr P).f 0).hom (Cochain.ofHom a)))).rightShift
      1 0 rfl = _
  rw [hc]
  change (mappingCone.descCochain φ ((0 : ℤ).negOnePow • Cochain.ofHom a)
    (0 : Cochain G K 1) rfl).rightShift 1 0 rfl = _
  rw [Int.negOnePow_zero, one_smul, mappingCone.descCochain, Cochain.comp_zero, add_zero]
  apply Cochain.ext₀
  intro p
  rw [Cochain.rightShift_v _ 1 0 rfl p p (add_zero p) (p + 1) rfl,
    Cochain.comp_v _ _ _ p (p + 1) (p + 1) rfl (add_zero _), Cochain.ofHom_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f]
  change _ = ((mappingCone.fst φ).1.rightShift 1 0 (zero_add 1)).v p p (add_zero p) ≫ a.f (p + 1)
  rw [Cochain.rightShift_v _ 1 0 _ p p (add_zero p) (p + 1) rfl]
  simp only [shiftFunctorObjXIso, XIsoOfEq_rfl, Iso.refl_inv, Category.comp_id]

private theorem coneProjection_eq [Limits.HasBinaryBiproducts A] (ψ : F ⟶ G) :
    coneProjection ψ = -(mappingCone.triangle ψ).mor₃ := by
  ext1 i
  change ((mappingCone.fst ψ).1.rightShift 1 0 (zero_add 1)).v i i (add_zero i) =
    -((-(mappingCone.fst ψ).1).rightShift 1 0 (zero_add 1)).v i i (add_zero i)
  rw [Cochain.rightShift_neg, Cochain.neg_v, neg_neg]

private theorem boundary_projection (x : (Q).obj F ⟶ (Q).obj K) :
    sourceConeBoundary k K φ x = (Q).map (coneProjection φ) ≫ homotopyShiftClass 1 x := by
  obtain ⟨a, rfl⟩ := (Q).map_surjective x
  rw [homotopyShiftClass_map, ← (Q).map_comp]
  have h := linearHomHZeroEquiv_map k (coneBoundaryChain k K φ) a
    (coneProjection φ ≫ a⟦(1 : ℤ)⟧') (coneBoundaryChain_apply k K φ a)
  rw [coneBoundaryChain, homologyMap_comp, homologyMap_comp] at h
  exact h

/-- The connecting map commutes with every target morphism in the
homotopy category. On its codomain the target morphism is suspended. -/
theorem sourceConeBoundary_naturality {L : CochainComplex A ℤ}
    (x : (Q).obj F ⟶ (Q).obj K) (y : (Q).obj K ⟶ (Q).obj L) :
    sourceConeBoundary k L φ (x ≫ y) =
      sourceConeBoundary k K φ x ≫ homotopyShiftClass 1 y := by
  rw [boundary_projection, boundary_projection, Category.assoc]
  unfold homotopyShiftClass
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app_assoc]

section Standard

variable [Limits.HasBinaryBiproducts A] (ψ : F ⟶ G)

/-- The signed boundary is minus the standard cone connecting map
followed by the suspension of the input class. -/
theorem sourceConeBoundary_triangle (x : (Q).obj F ⟶ (Q).obj K) :
    sourceConeBoundary k K ψ x =
      -((Q).map (mappingCone.triangle ψ).mor₃ ≫ homotopyShiftClass 1 x) := by
  rw [boundary_projection, coneProjection_eq, Functor.map_neg, Preadditive.neg_comp]

/-- The same comparison with the third arrow of the distinguished triangle,
using the shift comparison of the homotopy quotient on the target. -/
theorem sourceConeBoundary_triangleh (x : (Q).obj F ⟶ (Q).obj K) :
    sourceConeBoundary k K ψ x ≫ ((Q).commShiftIso (1 : ℤ)).hom.app K =
      -((mappingCone.triangleh ψ).mor₃ ≫ x⟦(1 : ℤ)⟧') := by
  rw [sourceConeBoundary_triangle, Preadditive.neg_comp, homotopyShiftClass,
    Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  simp only [Functor.comp_obj, Category.comp_id]
  change _ = -(((Q).map (mappingCone.triangle ψ).mor₃ ≫
    ((Q).commShiftIso (1 : ℤ)).hom.app F) ≫ x⟦(1 : ℤ)⟧')
  rw [Category.assoc]
  rfl

/-- A strict square from ψ to ψ' acts contravariantly on the boundary.
The source side acts on the input, and the canonical cone map on the output. -/
theorem sourceConeBoundary_naturality_source {F' G' : CochainComplex A ℤ}
    (ψ' : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G') (h : ψ ≫ b = a ≫ ψ')
    (x : (Q).obj F' ⟶ (Q).obj K) :
    sourceConeBoundary k K ψ ((Q).map a ≫ x) =
      (Q).map (mappingCone.map ψ ψ' a b h) ≫ sourceConeBoundary k K ψ' x := by
  have hc : mappingCone.map ψ ψ' a b h ≫ (mappingCone.triangle ψ').mor₃ =
      (mappingCone.triangle ψ).mor₃ ≫ a⟦(1 : ℤ)⟧' :=
    (mappingCone.triangleMap ψ ψ' a b h).comm₃.symm
  obtain ⟨f, rfl⟩ := (Q).map_surjective x
  rw [sourceConeBoundary_triangle, sourceConeBoundary_triangle, ← (Q).map_comp,
    homotopyShiftClass_map, homotopyShiftClass_map, Preadditive.comp_neg,
    ← Category.assoc, ← (Q).map_comp, ← (Q).map_comp, ← (Q).map_comp, hc,
    Category.assoc, (CategoryTheory.shiftFunctor _ (1 : ℤ)).map_comp a f]

/-- The connecting map is natural in a source square and a target map simultaneously. -/
theorem sourceConeBoundary_naturality_mixed {F' G' L : CochainComplex A ℤ}
    (ψ' : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G') (h : ψ ≫ b = a ≫ ψ')
    (x : (Q).obj F' ⟶ (Q).obj K) (y : (Q).obj K ⟶ (Q).obj L) :
    sourceConeBoundary k L ψ ((Q).map a ≫ x ≫ y) =
      (Q).map (mappingCone.map ψ ψ' a b h) ≫
        (sourceConeBoundary k K ψ' x ≫ homotopyShiftClass 1 y) := by
  rw [sourceConeBoundary_naturality_source, sourceConeBoundary_naturality]

section FixedTarget

/-- Simultaneously shifting source and target is a linear equivalence
on homotopy classes, since the shift on the quotient is fully faithful. -/
private def shiftClasses (X Y : CochainComplex A ℤ) :
    ((Q).obj X ⟶ (Q).obj Y) ≃ₗ[k] ((Q).obj (X⟦(1 : ℤ)⟧) ⟶ (Q).obj (Y⟦(1 : ℤ)⟧)) := by
  let S := CategoryTheory.shiftFunctor (HomotopyCategory A (up ℤ)) (1 : ℤ)
  let e := (Q).commShiftIso (1 : ℤ)
  have hs : Function.Bijective (fun x : (Q).obj X ⟶ (Q).obj Y => S.map x) :=
    ⟨S.map_injective, S.map_surjective⟩
  exact LinearEquiv.ofBijective (homotopyShiftClassLinear k 1 X Y)
    ((Iso.homCongr (e.app X).symm (e.app Y).symm).bijective.comp hs)

private def cancelTarget (X : CochainComplex A ℤ) :
    ((Q).obj X ⟶ (Q).obj ((K⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧)) ≃ₗ[k] ((Q).obj X ⟶ (Q).obj K) :=
  Linear.homCongr k (Iso.refl _)
    ((Q).mapIso ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (neg_add_cancel _)).app K))

omit [Limits.HasBinaryBiproducts A] in
private theorem cancelTarget_pre {X Y : CochainComplex A ℤ} (a : (Q).obj X ⟶ (Q).obj Y)
    (x : (Q).obj Y ⟶ (Q).obj ((K⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧)) :
    cancelTarget k K X (a ≫ x) = a ≫ cancelTarget k K Y x := by
  simp only [cancelTarget, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc]

private def shiftToSource (X : CochainComplex A ℤ) :
    ((Q).obj X ⟶ (Q).obj (K⟦(-1 : ℤ)⟧)) ≃ₗ[k] ((Q).obj (X⟦(1 : ℤ)⟧) ⟶ (Q).obj K) :=
  (shiftClasses k X (K⟦(-1 : ℤ)⟧)).trans (cancelTarget k K (X⟦(1 : ℤ)⟧))

omit [Limits.HasBinaryBiproducts A] in
private theorem shiftToSource_pre (x : (Q).obj G ⟶ (Q).obj (K⟦(-1 : ℤ)⟧)) :
    shiftToSource k K F ((Q).map ψ ≫ x) =
      (Q).map (ψ⟦(1 : ℤ)⟧') ≫ shiftToSource k K G x := by
  obtain ⟨f, rfl⟩ := (Q).map_surjective x
  change cancelTarget k K _ (homotopyShiftClass 1 ((Q).map ψ ≫ (Q).map f)) =
    _ ≫ cancelTarget k K _ (homotopyShiftClass 1 ((Q).map f))
  rw [← (Q).map_comp, homotopyShiftClass_map, homotopyShiftClass_map,
    Functor.map_comp, Functor.map_comp, cancelTarget_pre]

/-- For a fixed target the incoming boundary is precomposition by the
negative of Mathlib's third triangle arrow. -/
def shiftedSourceBoundary :
    ((Q).obj (F⟦(1 : ℤ)⟧) ⟶ (Q).obj K) →ₗ[k] ((Q).obj (mappingCone ψ) ⟶ (Q).obj K) :=
  Linear.leftComp k ((Q).obj K) (-((Q).map (mappingCone.triangle ψ).mor₃))

/-- Moving the suspension to the source recovers the original signed boundary. -/
theorem shiftedSourceBoundary_shift (x : (Q).obj F ⟶ (Q).obj K) :
    shiftedSourceBoundary k (K⟦(1 : ℤ)⟧) ψ (homotopyShiftClass 1 x) =
      sourceConeBoundary k K ψ x := by
  rw [sourceConeBoundary_triangle, ← Preadditive.neg_comp]
  rfl

private theorem cancelTarget_boundary (x : (Q).obj F ⟶ (Q).obj (K⟦(-1 : ℤ)⟧)) :
    cancelTarget k K _ (sourceConeBoundary k (K⟦(-1 : ℤ)⟧) ψ x) =
      shiftedSourceBoundary k K ψ (shiftToSource k K F x) := by
  rw [sourceConeBoundary_triangle, ← Preadditive.neg_comp, cancelTarget_pre]
  rfl

/-- With target K held fixed, the preceding exact segment is
[G[1],K] → [F[1],K] → [Cone ψ,K] → [G,K] → [F,K]. -/
theorem shiftedSourceCone_exact :
    Function.Exact (fun x : (Q).obj (G⟦(1 : ℤ)⟧) ⟶ (Q).obj K => (Q).map (ψ⟦(1 : ℤ)⟧') ≫ x)
      (shiftedSourceBoundary k K ψ) ∧
    Function.Exact (shiftedSourceBoundary k K ψ)
      (fun x => (Q).map (mappingCone.inr ψ) ≫ x) ∧
    Function.Exact (fun x : (Q).obj (mappingCone ψ) ⟶ (Q).obj K =>
      (Q).map (mappingCone.inr ψ) ≫ x) (fun x => (Q).map ψ ≫ x) := by
  obtain ⟨h₁, h₂, h₃⟩ := sourceConeHomotopy_exact k (K⟦(-1 : ℤ)⟧) ψ
  refine ⟨?_, ?_, ?_⟩
  · exact transferExact (shiftToSource k K G) (shiftToSource k K F)
      (cancelTarget k K (mappingCone ψ)) h₁ (shiftToSource_pre k K ψ) (cancelTarget_boundary k K ψ)
  · exact transferExact (shiftToSource k K F) (cancelTarget k K (mappingCone ψ))
      (cancelTarget k K G) h₂ (cancelTarget_boundary k K ψ)
      (cancelTarget_pre k K ((Q).map (mappingCone.inr ψ)))
  · exact transferExact (cancelTarget k K (mappingCone ψ)) (cancelTarget k K G)
      (cancelTarget k K F) h₃ (cancelTarget_pre k K ((Q).map (mappingCone.inr ψ)))
      (cancelTarget_pre k K ((Q).map ψ))

end FixedTarget

end Standard

end Boundary

end GLCFoundations
