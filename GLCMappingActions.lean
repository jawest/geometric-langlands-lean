import GLCMappingHOne
import GLCMappingHZeroCategory

/-!
# Actions of degree-zero classes on normalized mapping homology

Use the natural comparison with shifted homotopy classes to descend the
two actions of ordinary chain maps. They are bilinear, unital, associative
and commute with each other. No composition of higher simplices is used.
-/

open CategoryTheory ComplexShape HomologicalComplex
set_option warningAsError true

noncomputable section

universe u v

namespace GLCFoundations

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {E F G H : CochainComplex A ℤ}

local notation "KQ" => HomotopyCategory.quotient A (up ℤ)

/-- The shift on the quotient, with endpoints written as quotients of shifts. -/
def homotopyShiftClass (i : ℤ) (x : (KQ).obj G ⟶ (KQ).obj H) :
    (KQ).obj (G⟦i⟧) ⟶ (KQ).obj (H⟦i⟧) :=
  ((KQ).commShiftIso i).hom.app G ≫ x⟦i⟧' ≫ ((KQ).commShiftIso i).inv.app H

theorem homotopyShiftClass_map (i : ℤ) (b : G ⟶ H) :
    homotopyShiftClass i ((KQ).map b) = (KQ).map (b⟦i⟧') := by
  have h := ((KQ).commShiftIso i).hom.naturality b
  simp only [Functor.comp_map] at h
  rw [homotopyShiftClass, ← Category.assoc, ← h, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

private theorem homotopyShiftClass_id (i : ℤ) (G : CochainComplex A ℤ) :
    homotopyShiftClass i (𝟙 ((KQ).obj G)) = 𝟙 ((KQ).obj (G⟦i⟧)) := by
  rw [← (KQ).map_id, homotopyShiftClass_map, CategoryTheory.Functor.map_id, (KQ).map_id]

private theorem homotopyShiftClass_comp (i : ℤ) (x : (KQ).obj F ⟶ (KQ).obj G)
    (y : (KQ).obj G ⟶ (KQ).obj H) :
    homotopyShiftClass i (x ≫ y) = homotopyShiftClass i x ≫ homotopyShiftClass i y := by
  obtain ⟨a, rfl⟩ := (KQ).map_surjective x
  obtain ⟨b, rfl⟩ := (KQ).map_surjective y
  rw [← (KQ).map_comp, homotopyShiftClass_map, homotopyShiftClass_map, homotopyShiftClass_map,
    Functor.map_comp, Functor.map_comp]

/-- Linear transport of a homotopy class along a shift. -/
def homotopyShiftClassLinear (i : ℤ) (G H : CochainComplex A ℤ) :
    ((KQ).obj G ⟶ (KQ).obj H) →ₗ[k] ((KQ).obj (G⟦i⟧) ⟶ (KQ).obj (H⟦i⟧)) where
  toFun := homotopyShiftClass i
  map_add' x y := by
    simp only [homotopyShiftClass, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r x := by
    obtain ⟨b, rfl⟩ := (KQ).map_surjective x
    have hs : (r • b)⟦i⟧' = r • b⟦i⟧' := by ext1 j; rfl
    rw [RingHom.id_apply, ← (KQ).map_smul, homotopyShiftClass_map,
      homotopyShiftClass_map, hs, (KQ).map_smul]

/-- Degree n homology of the normalized simplicial mapping module. -/
abbrev mappingHomology (n : ℕ) (F G : CochainComplex A ℤ) : ModuleCat.{u} k :=
  (Abelian.DoldKan.N.obj (mappingModule k F G)).homology n

/-- Precomposition by an H⁰ class is bilinear in the class and the Hₙ argument. -/
def normalizedPre (n : ℕ) (E F G : CochainComplex A ℤ) :
    normalizedHom k E F →ₗ[k] mappingHomology k n F G →ₗ[k] mappingHomology k n E G :=
  ((Linear.comp (S := k) ((KQ).obj E) ((KQ).obj F) ((KQ).obj (G⟦-(n : ℤ)⟧))).compl₁₂
    (normalizedHomotopyEquiv k E F).toLinearMap
    (normalizedShiftedHomEquiv k F G n).toLinearMap).compr₂
      (normalizedShiftedHomEquiv k E G n).symm.toLinearMap

/-- Postcomposition by an H⁰ class shifts the acting morphism by −n. -/
def normalizedPost (n : ℕ) (F G H : CochainComplex A ℤ) :
    mappingHomology k n F G →ₗ[k] normalizedHom k G H →ₗ[k] mappingHomology k n F H :=
  ((Linear.comp (S := k) ((KQ).obj F) ((KQ).obj (G⟦-(n : ℤ)⟧))
    ((KQ).obj (H⟦-(n : ℤ)⟧))).compl₁₂
    (normalizedShiftedHomEquiv k F G n).toLinearMap
    ((homotopyShiftClassLinear k (-(n : ℤ)) G H).comp
      (normalizedHomotopyEquiv k G H).toLinearMap)).compr₂
      (normalizedShiftedHomEquiv k F H n).symm.toLinearMap

variable (n : ℕ)

theorem normalizedShiftedHomEquiv_pre (x : normalizedHom k E F) (z : mappingHomology k n F G) :
    normalizedShiftedHomEquiv k E G n (normalizedPre k n E F G x z) =
      normalizedHomotopyEquiv k E F x ≫ normalizedShiftedHomEquiv k F G n z :=
  (normalizedShiftedHomEquiv k E G n).apply_symm_apply _

theorem normalizedShiftedHomEquiv_post (z : mappingHomology k n F G)
    (y : normalizedHom k G H) :
    normalizedShiftedHomEquiv k F H n (normalizedPost k n F G H z y) =
      normalizedShiftedHomEquiv k F G n z ≫
        homotopyShiftClass (-(n : ℤ)) (normalizedHomotopyEquiv k G H y) :=
  (normalizedShiftedHomEquiv k F H n).apply_symm_apply _

@[simp]
theorem normalizedPre_id (z : mappingHomology k n F G) :
    normalizedPre k n F F G (normalizedId k F) z = z := by
  apply (normalizedShiftedHomEquiv k F G n).injective
  rw [normalizedShiftedHomEquiv_pre, normalizedHomotopyEquiv_id, Category.id_comp]

@[simp]
theorem normalizedPost_id (z : mappingHomology k n F G) :
    normalizedPost k n F G G z (normalizedId k G) = z := by
  apply (normalizedShiftedHomEquiv k F G n).injective
  rw [normalizedShiftedHomEquiv_post, normalizedHomotopyEquiv_id, homotopyShiftClass_id,
    Category.comp_id]

theorem normalizedPre_comp (x : normalizedHom k E F) (y : normalizedHom k F G)
    (z : mappingHomology k n G H) :
    normalizedPre k n E G H (normalizedComp k E F G x y) z =
      normalizedPre k n E F H x (normalizedPre k n F G H y z) := by
  apply (normalizedShiftedHomEquiv k E H n).injective
  simp only [normalizedShiftedHomEquiv_pre, normalizedHomotopyEquiv_comp, Category.assoc]

theorem normalizedPost_comp (z : mappingHomology k n E F)
    (x : normalizedHom k F G) (y : normalizedHom k G H) :
    normalizedPost k n E F H z (normalizedComp k F G H x y) =
      normalizedPost k n E G H (normalizedPost k n E F G z x) y := by
  apply (normalizedShiftedHomEquiv k E H n).injective
  simp only [normalizedShiftedHomEquiv_post, normalizedHomotopyEquiv_comp,
    homotopyShiftClass_comp, Category.assoc]

theorem normalizedPre_post (x : normalizedHom k E F) (z : mappingHomology k n F G)
    (y : normalizedHom k G H) :
    normalizedPre k n E F H x (normalizedPost k n F G H z y) =
      normalizedPost k n E G H (normalizedPre k n E F G x z) y := by
  apply (normalizedShiftedHomEquiv k E H n).injective
  simp only [normalizedShiftedHomEquiv_pre, normalizedShiftedHomEquiv_post, Category.assoc]

/-- The actions recover the map on normalized homology induced by the actual
simplicial map for any pair of chain-map representatives. -/
theorem normalizedActions_map (a : E ⟶ F) (b : G ⟶ H) (z : mappingHomology k n F G) :
    (homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) n).hom z =
      normalizedPre k n E F H (mappingClass k E F a)
        (normalizedPost k n F G H z (mappingClass k G H b)) := by
  apply (normalizedShiftedHomEquiv k E H n).injective
  rw [normalizedShiftedHomEquiv_naturality, normalizedShiftedHomEquiv_pre,
    normalizedShiftedHomEquiv_post, normalizedHomotopyEquiv_mappingClass,
    normalizedHomotopyEquiv_mappingClass, homotopyShiftClass_map]

/-- Any two homotopic chain maps supply the same acting class. -/
theorem mappingClass_homotopy {a a' : E ⟶ F} (h : Homotopy a a') :
    mappingClass k E F a = mappingClass k E F a' := by
  apply (normalizedHomotopyEquiv k E F).injective
  rw [normalizedHomotopyEquiv_mappingClass, normalizedHomotopyEquiv_mappingClass]
  exact HomotopyCategory.eq_of_homotopy _ _ h

/-- The actual induced morphism before descent to homotopy classes. -/
abbrev normalizedActionMap (a : E ⟶ F) (b : G ⟶ H) :
    mappingHomology k n F G ⟶ mappingHomology k n E H :=
  homologyMap (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) n

/-- Representative independence is an equality of the induced module morphisms. -/
theorem normalizedActions_homotopy {a a' : E ⟶ F} {b b' : G ⟶ H}
    (ha : Homotopy a a') (hb : Homotopy b b') :
    normalizedActionMap k n a b = normalizedActionMap k n a' b' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  unfold normalizedActionMap
  rw [normalizedActions_map, normalizedActions_map, mappingClass_homotopy k ha,
    mappingClass_homotopy k hb]

theorem normalizedActions_null_source {a : E ⟶ F} (ha : Homotopy a 0) (b : G ⟶ H) :
    normalizedActionMap k n a b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  unfold normalizedActionMap
  rw [normalizedActions_map, mappingClass_homotopy k ha, map_zero, map_zero]
  rfl

theorem normalizedActions_null_target (a : E ⟶ F) {b : G ⟶ H} (hb : Homotopy b 0) :
    normalizedActionMap k n a b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  unfold normalizedActionMap
  rw [normalizedActions_map, mappingClass_homotopy k hb, map_zero, map_zero, map_zero]
  rfl

/-- The joint action is linear separately in each of the two acting classes. -/
def normalizedActionsLinear (E F G H : CochainComplex A ℤ) :
    normalizedHom k E F →ₗ[k] normalizedHom k G H →ₗ[k]
      mappingHomology k n F G →ₗ[k] mappingHomology k n E H :=
  (LinearMap.llcomp k (mappingHomology k n F G) (mappingHomology k n F H)
    (mappingHomology k n E H)).compl₁₂ (normalizedPre k n E F H) (normalizedPost k n F G H).flip

/-- Simultaneous action by two classes on the normalized homology module. -/
def normalizedActions (x : normalizedHom k E F) (y : normalizedHom k G H) :
    mappingHomology k n F G ⟶ mappingHomology k n E H :=
  ModuleCat.ofHom (normalizedActionsLinear k n E F G H x y)

theorem normalizedActions_apply (x : normalizedHom k E F) (y : normalizedHom k G H)
    (z : mappingHomology k n F G) :
    (normalizedActions k n x y).hom z =
      normalizedPre k n E F H x (normalizedPost k n F G H z y) := by
  unfold normalizedActions normalizedActionsLinear
  rw [ModuleCat.hom_ofHom, LinearMap.compl₁₂_apply, LinearMap.llcomp_apply, LinearMap.flip_apply]

theorem normalizedActions_mappingClass (a : E ⟶ F) (b : G ⟶ H) :
    normalizedActions k n (mappingClass k E F a) (mappingClass k G H b) =
      normalizedActionMap k n a b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [normalizedActions_apply]
  exact (normalizedActions_map k n a b z).symm

theorem normalizedActions_id (F G : CochainComplex A ℤ) :
    normalizedActions k n (normalizedId k F) (normalizedId k G) =
      𝟙 (mappingHomology k n F G) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [normalizedActions_apply, normalizedPost_id, normalizedPre_id, ModuleCat.hom_id,
    LinearMap.id_apply]

theorem normalizedActions_comp {D I : CochainComplex A ℤ}
    (x : normalizedHom k E F) (y : normalizedHom k G H)
    (x' : normalizedHom k D E) (y' : normalizedHom k H I) :
    normalizedActions k n (normalizedComp k D E F x' x) (normalizedComp k G H I y y') =
      normalizedActions k n x y ≫ normalizedActions k n x' y' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, normalizedActions_apply,
    normalizedActions_apply, normalizedActions_apply, normalizedPre_comp, normalizedPost_comp,
    normalizedPre_post k n x]

/-- The normalized mapping homology bifunctor on the ordinary H⁰ category. -/
def normalizedHomologyBifunctor :
    (MappingHZero k A)ᵒᵖ × MappingHZero k A ⥤ ModuleCat.{u} k where
  obj X := mappingHomology k n X.1.unop.complex X.2.complex
  map f := normalizedActions k n f.1.unop f.2
  map_id X := normalizedActions_id k n X.1.unop.complex X.2.complex
  map_comp f g := normalizedActions_comp k n f.1.unop f.2 g.1.unop g.2

theorem mappingClass_surjective (E F : CochainComplex A ℤ) :
    Function.Surjective (mappingClass k E F) :=
  (Moore.vertexClass_surjective (mappingModule k E F)).comp (vertexHomEquiv k E F).symm.surjective

/-- The degree-zero specialization is the existing two-sided composition on H₀. -/
theorem normalizedActions_zero (x : normalizedHom k E F) (y : normalizedHom k G H)
    (z : normalizedHom k F G) :
    (normalizedActions k 0 x y).hom z =
      normalizedComp k E F H x (normalizedComp k F G H z y) := by
  obtain ⟨a, rfl⟩ := mappingClass_surjective k E F x
  obtain ⟨b, rfl⟩ := mappingClass_surjective k G H y
  rw [normalizedActions_mappingClass]
  exact normalizedComp_action k a b z

open Moore Simplicial

/-- In degree one the actions take the class of an actual based edge to the
class of its image under the simplicial map. -/
theorem normalizedActions_edgeClass (a : E ⟶ F) (b : G ⟶ H)
    (e : basedEdges (mappingModule k F G)) :
    edgeClass (mappingModule k E H) (mapBasedEdge (mappingModule k F G)
      ((simplicialMapping k).map (a.op, b)) e) =
    (normalizedActions k 1 (mappingClass k E F a) (mappingClass k G H b)).hom
      (edgeClass (mappingModule k F G) e) := by
  rw [normalizedActions_mappingClass]
  exact (edgeClass_naturality (mappingModule k F G) (Y := mappingModule k E H)
    ((simplicialMapping k).map (a.op, b)) e).symm

/-- When the target representative is nullhomotopic, the image of every
based edge bounds an actual triangle with two zero faces. -/
theorem normalizedActions_edge_null (a : E ⟶ F) {b : G ⟶ H} (hb : Homotopy b 0)
    (e : basedEdges (mappingModule k F G)) :
    ∃ t : (mappingModule k E H) _⦋2⦌,
      ((mappingModule k E H).δ (0 : Fin 3)).hom t =
        (mapBasedEdge (mappingModule k F G) ((simplicialMapping k).map (a.op, b)) e).val ∧
      ((mappingModule k E H).δ (1 : Fin 3)).hom t = 0 ∧
      ((mappingModule k E H).δ (2 : Fin 3)).hom t = 0 := by
  apply (edgeClass_eq_iff_triangle (mappingModule k E H)
    (mapBasedEdge (mappingModule k F G) ((simplicialMapping k).map (a.op, b)) e) 0).mp
  rw [normalizedActions_edgeClass, normalizedActions_mappingClass,
    normalizedActions_null_target k 1 a hb, map_zero]
  rfl

end GLCFoundations
