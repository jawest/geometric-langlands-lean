import GLCMappingHZero
import GLCDgMappingShift
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Normalized homology and shifted homotopy classes

The naturality of good truncation and the target shift identify normalized
homology in degree n with maps into the target shifted by −n, modulo chain
homotopy. In degree one this classifies based edges modulo Moore triangles.
-/

open CategoryTheory ComplexShape CochainComplex.HomComplex
set_option warningAsError true

noncomputable section

universe u v

namespace GLCFoundations

section Truncation

open HomologicalComplex

variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ}

/-- Extending by zero commutes with passage to the opposite, also on maps. -/
private theorem extend_op_naturality {P Q : ChainComplex C ℕ} (f : P ⟶ Q) (i : Option ℕ) :
    extend.mapX f i ≫ (extend.XOpIso Q i).hom.unop =
      (extend.XOpIso P i).hom.unop ≫ (extend.mapX ((opFunctor C (down ℕ)).map f.op) i).unop := by
  cases i with
  | none => exact (extend.isZero_X P rfl).eq_of_src _ _
  | some j =>
    change f.f j ≫ 𝟙 _ = 𝟙 _ ≫ f.f j
    rw [Category.comp_id, Category.id_comp]

private theorem truncationIso_naturality (f : K ⟶ L) :
    extendMap (truncLE'Map f embeddingDownNat) embeddingDownNat ≫
        (L.truncLEIso embeddingDownNat).inv =
      (K.truncLEIso embeddingDownNat).inv ≫ truncLEMap f embeddingDownNat := by
  ext1 j
  exact extend_op_naturality (truncLE'Map f embeddingDownNat) (embeddingDownNat.r j)

theorem goodTruncationHomologyIso_naturality (f : K ⟶ L) (n : ℕ) :
    homologyMap (truncLE'Map f embeddingDownNat) n ≫ (goodTruncationHomologyIso L n).hom =
      (goodTruncationHomologyIso K n).hom ≫ homologyMap f (-(n : ℤ)) := by
  let e := embeddingDownNat
  let p := truncLE'Map f e
  let i := e.f n
  have h := extendHomologyIso_hom_naturality p e (j := n) rfl
  change homologyMap p n ≫ ((L.truncLE' e).extendHomologyIso e (j := n) rfl).inv ≫
      homologyMap (L.truncLEIso e).inv i ≫ homologyMap (L.ιTruncLE e) i =
    (((K.truncLE' e).extendHomologyIso e (j := n) rfl).inv ≫
      homologyMap (K.truncLEIso e).inv i ≫ homologyMap (K.ιTruncLE e) i) ≫ homologyMap f i
  rw [← cancel_epi ((K.truncLE' e).extendHomologyIso e (j := n) rfl).hom,
    ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
    Iso.hom_inv_id_assoc, ← homologyMap_comp, ← homologyMap_comp,
    ← homologyMap_comp, ← homologyMap_comp, ← Category.assoc, truncationIso_naturality f,
    Category.assoc, ιTruncLE_naturality, Category.assoc]

end Truncation

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {E F G H : CochainComplex A ℤ}

theorem linearHomTargetShiftIso_naturality_target (F : CochainComplex A ℤ) (g : G ⟶ H) (a : ℤ) :
    (shiftFunctor _ a).map (postcompose (R := k) (F := F) g) ≫
      (linearHomTargetShiftIso k F H a).hom =
    (linearHomTargetShiftIso k F G a).hom ≫ postcompose (R := k) ((shiftFunctor _ a).map g) := by
  ext1 i
  ext z
  change (z.comp (Cochain.ofHom g) (add_zero (i+a))).rightShift a i rfl =
    (z.rightShift a i rfl).comp (Cochain.ofHom ((shiftFunctor _ a).map g)) (add_zero i)
  ext p q hpq
  have hpq' : p + (i+a) = q+a := by rw [← add_assoc, hpq]
  rw [Cochain.rightShift_v _ a i rfl p q hpq (q+a) hpq',
    Cochain.comp_v _ _ _ p (q+a) (q+a) hpq' (add_zero _),
    Cochain.comp_v _ _ _ p q q hpq (add_zero _),
    Cochain.rightShift_v z a i rfl p q hpq (q+a) hpq', Cochain.ofHom_v, Cochain.ofHom_v]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_inv, Category.comp_id, CochainComplex.shiftFunctor_map_f']

open HomologicalComplex

private theorem square_comp {C : Type*} [Category C] {X X' Y Y' Z Z' : C}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'} {u : X ≅ Y} {u' : X' ≅ Y'}
    {v : Y ≅ Z} {v' : Y' ≅ Z'}
    (hu : f ≫ u'.hom = u.hom ≫ g) (hv : g ≫ v'.hom = v.hom ≫ h) :
    f ≫ (u' ≪≫ v').hom = (u ≪≫ v).hom ≫ h := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hu, Category.assoc,
    hv, Category.assoc]

private theorem square_symm {C : Type*} [Category C] {X X' Y Y' : C}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {u : X ≅ Y} {u' : X' ≅ Y'}
    (hu : f ≫ u'.hom = u.hom ≫ g) :
    g ≫ u'.symm.hom = u.symm.hom ≫ f := by
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi u.hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← hu, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem square_map {C D : Type*} [Category C] [Category D] (T : C ⥤ D)
    {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} {u : X ≅ Y} {u' : X' ≅ Y'}
    (hu : f ≫ u'.hom = u.hom ≫ g) :
    T.map f ≫ (T.mapIso u').hom = (T.mapIso u).hom ≫ T.map g := by
  rw [CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_hom,
    ← T.map_comp, hu, T.map_comp]

/-- Naturality of the comparison with the original Hom complex in both arguments. -/
theorem simplicialMappingHomologyIso_naturality (a : E ⟶ F) (b : G ⟶ H) (n : ℕ) :
    homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) n ≫
      (simplicialMappingHomologyIso k E H n).hom =
    (simplicialMappingHomologyIso k F G n).hom ≫
      homologyMap (precompose (R := k) (G := G) a ≫ postcompose b) (-(n : ℤ)) := by
  let g := precompose (R := k) (G := G) a ≫ postcompose b
  have h : Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b)) ≫
      ((simplicialMappingNormalization k).app (Opposite.op E, H)).hom =
    ((simplicialMappingNormalization k).app (Opposite.op F, G)).hom ≫
      truncLE'Map g embeddingDownNat :=
    (simplicialMappingNormalization (A := A) k).hom.naturality
      (X := (Opposite.op F, G)) (Y := (Opposite.op E, H)) (a.op, b)
  exact square_comp (square_map (homologyFunctor (ModuleCat.{u} k) (down ℕ) n) h)
    (goodTruncationHomologyIso_naturality g n)

private theorem shift_naturality (a : E ⟶ F) (b : G ⟶ H) (i : ℤ) :
    (shiftFunctor _ i).map (precompose (R := k) (G := G) a ≫ postcompose b) ≫
      (linearHomTargetShiftIso k E H i).hom =
    (linearHomTargetShiftIso k F G i).hom ≫
      precompose a ≫ postcompose ((shiftFunctor _ i).map b) := by
  rw [Functor.map_comp, Category.assoc, linearHomTargetShiftIso_naturality_target,
    ← Category.assoc, linearHomTargetShiftIso_naturality_source, Category.assoc]

/-- Shift the target by −n to read normalized Hₙ as normalized H₀. -/
def normalizedShiftIso (F G : CochainComplex A ℤ) (n : ℕ) :
    (Abelian.DoldKan.N.obj (mappingModule k F G)).homology n ≅
      (Abelian.DoldKan.N.obj (mappingModule k F (G⟦-(n : ℤ)⟧))).homology 0 :=
  simplicialMappingHomologyIso k F G n ≪≫
    ((CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} k) (-(n : ℤ)) 0 _
      (add_zero _)).app (linearHomComplex k F G)).symm ≪≫
    (homologyFunctor (ModuleCat.{u} k) (up ℤ) 0).mapIso
      (linearHomTargetShiftIso k F G (-(n : ℤ))) ≪≫
    (simplicialMappingHomologyIso k F (G⟦-(n : ℤ)⟧) 0).symm

theorem normalizedShiftIso_naturality (a : E ⟶ F) (b : G ⟶ H) (n : ℕ) :
    homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) n ≫
      (normalizedShiftIso k E H n).hom =
    (normalizedShiftIso k F G n).hom ≫ homologyMap (Abelian.DoldKan.N.map
      ((simplicialMapping k).map (a.op, (shiftFunctor _ (-(n : ℤ))).map b))) 0 := by
  let s := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} k) (-(n : ℤ)) 0 _ (add_zero _)
  let g := precompose (R := k) (G := G) a ≫ postcompose b
  have h : homologyMap ((shiftFunctor _ (-(n : ℤ))).map g) 0 ≫ (s.app _).hom =
      (s.app _).hom ≫ homologyMap g (-(n : ℤ)) := s.hom.naturality g
  exact square_comp (simplicialMappingHomologyIso_naturality k a b n)
    (square_comp (square_symm h)
      (square_comp (square_map (homologyFunctor (ModuleCat.{u} k) (up ℤ) 0)
        (shift_naturality k a b (-(n : ℤ))))
        (square_symm (simplicialMappingHomologyIso_naturality k a
          ((shiftFunctor _ (-(n : ℤ))).map b) 0))))

local notation "KQ" => HomotopyCategory.quotient A (up ℤ)

/-- Normalized degree n computes chain maps to the negative shift modulo homotopy. -/
def normalizedShiftedHomEquiv (F G : CochainComplex A ℤ) (n : ℕ) :
    (Abelian.DoldKan.N.obj (mappingModule k F G)).homology n ≃ₗ[k]
      ((KQ).obj F ⟶ (KQ).obj (G⟦-(n : ℤ)⟧)) :=
  (normalizedShiftIso k F G n).toLinearEquiv.trans
    (normalizedHomotopyEquiv k F (G⟦-(n : ℤ)⟧))

private theorem iso_naturality_apply {R : Type u} [Field R] {X X' Y Y' : ModuleCat.{u} R}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {e : X ≅ Y} {e' : X' ≅ Y'}
    (h : f ≫ e'.hom = e.hom ≫ g) (x : X) :
    e'.toLinearEquiv (f.hom x) = g.hom (e.toLinearEquiv x) :=
  congrArg (fun m => ModuleCat.Hom.hom m x) h

private theorem trans_naturality {V W : ModuleCat.{u} k} (f : V ⟶ W) (a : E ⟶ F) (b : G ⟶ H)
    (u : V ≅ (Abelian.DoldKan.N.obj (mappingModule k F G)).homology 0)
    (v : W ≅ (Abelian.DoldKan.N.obj (mappingModule k E H)).homology 0)
    (h : f ≫ v.hom = u.hom ≫
      homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) 0) (x : V) :
    (v.toLinearEquiv.trans (normalizedHomotopyEquiv k E H)) (f.hom x) =
      (KQ).map a ≫ (u.toLinearEquiv.trans (normalizedHomotopyEquiv k F G)) x ≫ (KQ).map b := by
  simp only [LinearEquiv.trans_apply]
  rw [iso_naturality_apply h x, normalizedHomotopyEquiv_naturality]

/-- Precomposition and shifted postcomposition describe the actual simplicial action. -/
theorem normalizedShiftedHomEquiv_naturality (a : E ⟶ F) (b : G ⟶ H) (n : ℕ)
    (z : (Abelian.DoldKan.N.obj (mappingModule k F G)).homology n) :
    normalizedShiftedHomEquiv k E H n ((homologyMap
      (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) n).hom z) =
    (KQ).map a ≫ normalizedShiftedHomEquiv k F G n z ≫
      (KQ).map ((shiftFunctor _ (-(n : ℤ))).map b) := by
  exact trans_naturality k (A := A) (E := E) (F := F) (G := G⟦-(n : ℤ)⟧) (H := H⟦-(n : ℤ)⟧)
    (V := (Abelian.DoldKan.N.obj (mappingModule k F G)).homology n)
    (W := (Abelian.DoldKan.N.obj (mappingModule k E H)).homology n)
    (homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) n)
    a ((shiftFunctor _ (-(n : ℤ))).map b)
    (normalizedShiftIso k F G n) (normalizedShiftIso k E H n)
    (normalizedShiftIso_naturality k a b n) z

open Moore Simplicial

/-- A based edge of the actual mapping module gives a shifted homotopy class. -/
def basedEdgeShiftedHom (F G : CochainComplex A ℤ) :
    basedEdges (mappingModule k F G) →ₗ[k] ((KQ).obj F ⟶ (KQ).obj (G⟦(-1 : ℤ)⟧)) :=
  (normalizedShiftedHomEquiv k F G 1).toLinearMap.comp (edgeClass (mappingModule k F G))

theorem basedEdgeShiftedHom_surjective (F G : CochainComplex A ℤ) :
    Function.Surjective (basedEdgeShiftedHom k F G) :=
  (normalizedShiftedHomEquiv k F G 1).surjective.comp (edgeClass_surjective (mappingModule k F G))

private theorem edge_transport {X : SimplicialObject (ModuleCat.{u} k)}
    {M : Type u} [AddCommGroup M] [Module k M]
    (p : (Abelian.DoldKan.N.obj X).homology 1 ≃ₗ[k] M) (x y : basedEdges X) :
    (p.toLinearMap.comp (edgeClass X)) x = (p.toLinearMap.comp (edgeClass X)) y ↔
      ∃ t : X _⦋2⦌, (X.δ 0).hom t = x.val ∧ (X.δ 1).hom t = y.val ∧ (X.δ 2).hom t = 0 := by
  rw [← edgeClass_eq_iff_triangle X x y]
  exact p.injective.eq_iff

/-- Equality of the shifted homotopy classes is witnessed by a single Moore triangle. -/
theorem basedEdgeShiftedHom_eq_iff (x y : basedEdges (mappingModule k F G)) :
    basedEdgeShiftedHom k F G x = basedEdgeShiftedHom k F G y ↔
      ∃ t : (mappingModule k F G) _⦋2⦌, ((mappingModule k F G).δ (0 : Fin 3)).hom t = x.val ∧
        ((mappingModule k F G).δ (1 : Fin 3)).hom t = y.val ∧
        ((mappingModule k F G).δ (2 : Fin 3)).hom t = 0 :=
  edge_transport k (X := mappingModule k F G) (normalizedShiftedHomEquiv k F G 1) x y

/-- Mapping an edge along two chain maps acts by precomposition
and shifted postcomposition on its associated chain-homotopy class. -/
theorem basedEdgeShiftedHom_naturality (a : E ⟶ F) (b : G ⟶ H)
    (x : basedEdges (mappingModule k F G)) :
    normalizedShiftedHomEquiv k E H 1 (edgeClass (mappingModule k E H)
      (mapBasedEdge (mappingModule k F G) ((simplicialMapping k).map (a.op, b)) x)) =
      (KQ).map a ≫ normalizedShiftedHomEquiv k F G 1 (edgeClass (mappingModule k F G) x) ≫
        (KQ).map ((shiftFunctor _ (-((1 : ℕ) : ℤ))).map b) := by
  rw [← edgeClass_naturality (mappingModule k F G) (Y := mappingModule k E H)
    ((simplicialMapping k).map (a.op, b)) x]
  exact normalizedShiftedHomEquiv_naturality k a b 1 (edgeClass (mappingModule k F G) x)

end GLCFoundations
