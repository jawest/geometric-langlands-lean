import GLCMappingActions
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Graded composition on normalized mapping homology

Transport composition of shifted maps modulo chain homotopy. We use the vertex
comparison at degree zero to fix the unit, and the shifted comparison in every
positive degree. This constructs a product on homology only.
-/

open CategoryTheory ComplexShape
set_option warningAsError true

noncomputable section
universe u v

namespace GLCFoundations

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {E F G H : CochainComplex A ℤ}

local notation "KQ" => HomotopyCategory.quotient A (up ℤ)

/-- Choose the vertex comparison followed by the inverse zero-shift isomorphism
at zero. In positive degrees use the all-degree shifted comparison directly. -/
def gradedHomEquiv (E F : CochainComplex A ℤ) (n : ℕ) :
    mappingHomology k n E F ≃ₗ[k] ((KQ).obj E ⟶ (KQ).obj (F⟦-(n : ℤ)⟧)) :=
  match n with
  | 0 => (normalizedHomotopyEquiv k E F).trans
      (Linear.homCongr k (Iso.refl ((KQ).obj E))
        ((KQ).mapIso ((shiftFunctorZero' _ (0 : ℤ) rfl).app F)).symm)
  | n + 1 => normalizedShiftedHomEquiv k E F (n + 1)

theorem gradedHomEquiv_succ (E F : CochainComplex A ℤ) (n : ℕ) :
    gradedHomEquiv k E F (n + 1) = normalizedShiftedHomEquiv k E F (n + 1) := rfl

theorem gradedHomEquiv_mappingClass (a : E ⟶ F) :
    gradedHomEquiv k E F 0 (mappingClass k E F a) =
      (KQ).map (ShiftedHom.mk₀ (0 : ℤ) rfl a) := by
  rw [gradedHomEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    normalizedHomotopyEquiv_mappingClass, Iso.refl_inv, Category.id_comp,
    ShiftedHom.mk₀, (KQ).map_comp]
  rfl

variable {m n p r : ℕ}

private theorem negDegreeAdd (h : m + n = r) :
    -(m : ℤ) + -(n : ℤ) = -(r : ℤ) := by omega

/-- Composition with an explicit output degree, to state the laws without casts.
The outer class is shifted by the negative degree of the inner class. -/
def normalizedProductOfEq (h : m + n = r) (E F G : CochainComplex A ℤ) :
    mappingHomology k m F G →ₗ[k] mappingHomology k n E F →ₗ[k] mappingHomology k r E G :=
  (((Linear.comp (S := k) ((KQ).obj E) ((KQ).obj (F⟦-(n : ℤ)⟧))
    ((KQ).obj ((G⟦-(m : ℤ)⟧)⟦-(n : ℤ)⟧))).compl₁₂
    (gradedHomEquiv k E F n).toLinearMap
    ((homotopyShiftClassLinear k (-(n : ℤ)) F (G⟦-(m : ℤ)⟧)).comp
      (gradedHomEquiv k F G m).toLinearMap)).compr₂
    ((gradedHomEquiv k E G r).symm.toLinearMap.comp
      (Linear.rightComp k ((KQ).obj E)
        ((KQ).map ((shiftFunctorAdd' _ _ _ _ (negDegreeAdd h)).inv.app G))))).flip

/-- The bilinear product Hₘ(F,G) × Hₙ(E,F) → Hₘ₊ₙ(E,G), outer class first. -/
abbrev normalizedProduct (m n : ℕ) (E F G : CochainComplex A ℤ) :=
  normalizedProductOfEq k (m := m) (n := n) rfl E F G

/-- Compute the product with arbitrary shifted chain-map representatives. -/
theorem gradedHomEquiv_product_map (h : m + n = r)
    (x : mappingHomology k m F G) (y : mappingHomology k n E F)
    (g : ShiftedHom F G (-(m : ℤ))) (f : ShiftedHom E F (-(n : ℤ)))
    (hx : gradedHomEquiv k F G m x = (KQ).map g)
    (hy : gradedHomEquiv k E F n y = (KQ).map f) :
    gradedHomEquiv k E G r (normalizedProductOfEq k h E F G x y) =
      (KQ).map (f.comp g (negDegreeAdd h)) := by
  change gradedHomEquiv k E G r ((gradedHomEquiv k E G r).symm
    ((gradedHomEquiv k E F n y ≫ homotopyShiftClass (-(n : ℤ)) (gradedHomEquiv k F G m x)) ≫
      (KQ).map ((shiftFunctorAdd' _ _ _ _ (negDegreeAdd h)).inv.app G))) = _
  rw [LinearEquiv.apply_symm_apply, hx, hy, homotopyShiftClass_map,
    ← (KQ).map_comp, ← (KQ).map_comp, Category.assoc]
  rfl

/-- Detect a nonzero product on shifted representatives in the homotopy category. -/
theorem normalizedProduct_ne_zero_iff
    (x : mappingHomology k m F G) (y : mappingHomology k n E F)
    (g : ShiftedHom F G (-(m : ℤ))) (f : ShiftedHom E F (-(n : ℤ)))
    (hx : gradedHomEquiv k F G m x = (KQ).map g)
    (hy : gradedHomEquiv k E F n y = (KQ).map f) :
    normalizedProduct k m n E F G x y ≠ 0 ↔
      (KQ).map (f.comp g (negDegreeAdd (m := m) (n := n) rfl)) ≠ 0 := by
  unfold normalizedProduct
  rw [← gradedHomEquiv_product_map k rfl x y g f hx hy, ne_eq, ne_eq,
    map_eq_zero_iff _ (gradedHomEquiv k E G (m + n)).injective]

private theorem product_iso_ne_zero
    (f : E ≅ F⟦-(n : ℤ)⟧) (g : F ≅ G⟦-(m : ℤ)⟧) (h : 𝟙 ((KQ).obj E) ≠ 0) :
    normalizedProduct k m n E F G ((gradedHomEquiv k F G m).symm ((KQ).map g.hom))
      ((gradedHomEquiv k E F n).symm ((KQ).map f.hom)) ≠ 0 := by
  refine (normalizedProduct_ne_zero_iff k (m := m) (n := n) (E := E) (F := F) (G := G)
    _ _ g.hom f.hom ((gradedHomEquiv k F G m).apply_symm_apply _)
    ((gradedHomEquiv k E F n).apply_symm_apply _)).mpr ?_
  intro hz
  apply h
  have aux {Y : CochainComplex A ℤ} (a : E ⟶ Y) [IsIso a]
      (ha : (KQ).map a = 0) : 𝟙 ((KQ).obj E) = 0 := by
    rw [← cancel_mono ((KQ).map a), Category.id_comp, Limits.zero_comp, ha]
  exact aux (f.hom ≫ g.hom⟦-(n : ℤ)⟧' ≫
    (shiftFunctorAdd' _ _ _ _ (negDegreeAdd (m := m) (n := n) rfl)).inv.app G) hz

private theorem product_iso_lift {B D : Type*}
    (a : B → mappingHomology k n E F) (b : D → mappingHomology k m F G)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (f : E ≅ F⟦-(n : ℤ)⟧) (g : F ≅ G⟦-(m : ℤ)⟧) (h : 𝟙 ((KQ).obj E) ≠ 0) :
    ∃ (e : B) (d : D), normalizedProduct k m n E F G (b d) (a e) ≠ 0 := by
  obtain ⟨e, he⟩ := ha ((gradedHomEquiv k E F n).symm ((KQ).map f.hom))
  obtain ⟨d, hd⟩ := hb ((gradedHomEquiv k F G m).symm ((KQ).map g.hom))
  refine ⟨e, d, ?_⟩
  rw [he, hd]
  exact product_iso_ne_zero k (m := m) (n := n) f g h

open Moore

/-- Two successive shifted isomorphisms out of a nonzero object in the
homotopy category yield based edges with nonzero product in H₂. -/
theorem exists_basedEdges_product_ne_zero (E F G : CochainComplex A ℤ)
    (f : E ≅ F⟦(-1 : ℤ)⟧) (g : F ≅ G⟦(-1 : ℤ)⟧) (h : 𝟙 ((KQ).obj E) ≠ 0) :
    ∃ (e : basedEdges (mappingModule k E F)) (d : basedEdges (mappingModule k F G)),
      normalizedProduct k 1 1 E F G (edgeClass (mappingModule k F G) d)
        (edgeClass (mappingModule k E F) e) ≠ 0 := by
  exact product_iso_lift k (m := 1) (n := 1) (E := E) (F := F) (G := G)
    (edgeClass (mappingModule k E F)) (edgeClass (mappingModule k F G))
    (edgeClass_surjective _) (edgeClass_surjective _) f g h

/-- Associativity, reindexing the left product by associativity of addition. -/
theorem normalizedProduct_assoc (x : mappingHomology k m G H)
    (y : mappingHomology k n F G) (z : mappingHomology k p E F) :
    normalizedProductOfEq k (Nat.add_assoc m n p) E F H (normalizedProduct k m n F G H x y) z =
      normalizedProduct k m (n + p) E G H x (normalizedProduct k n p E F G y z) := by
  obtain ⟨a, ha⟩ := (KQ).map_surjective (gradedHomEquiv k E F p z)
  obtain ⟨b, hb⟩ := (KQ).map_surjective (gradedHomEquiv k F G n y)
  obtain ⟨c, hc⟩ := (KQ).map_surjective (gradedHomEquiv k G H m x)
  have hxy := gradedHomEquiv_product_map k rfl x y c b hc.symm hb.symm
  have hyz := gradedHomEquiv_product_map k rfl y z b a hb.symm ha.symm
  apply (gradedHomEquiv k E H (m + (n + p))).injective
  refine (gradedHomEquiv_product_map k (Nat.add_assoc m n p) _ z _ a hxy ha.symm).trans ?_
  refine Eq.trans ?_ (gradedHomEquiv_product_map k rfl x _ c _ hc.symm hyz).symm
  exact congrArg (KQ).map (ShiftedHom.comp_assoc (X := E) (Y := F) (Z := G) (T := H)
    (a₁ := -(p : ℤ)) (a₂ := -(n : ℤ)) (a₃ := -(m : ℤ)) a b c
    (negDegreeAdd (m := n) (n := p) rfl) (negDegreeAdd (m := m) (n := n) rfl)
    (show -(m : ℤ) + -(n : ℤ) + -(p : ℤ) = -((m + (n + p) : ℕ) : ℤ) by omega)).symm

theorem normalizedProduct_zero_zero (x : normalizedHom k F G) (y : normalizedHom k E F) :
    normalizedProduct k 0 0 E F G x y = normalizedComp k E F G y x := by
  obtain ⟨g, rfl⟩ := mappingClass_surjective k F G x
  obtain ⟨f, rfl⟩ := mappingClass_surjective k E F y
  apply (gradedHomEquiv k E G 0).injective
  refine (gradedHomEquiv_product_map k rfl _ _ _ _
    (gradedHomEquiv_mappingClass k g) (gradedHomEquiv_mappingClass k f)).trans ?_
  rw [normalizedComp_mappingClass, gradedHomEquiv_mappingClass]
  exact congrArg (KQ).map (ShiftedHom.mk₀_comp_mk₀ f g (a := (0 : ℤ)) (b := 0) (c := 0)
    rfl rfl rfl)

/-- A degree-zero inner factor acts by the published source action. -/
theorem normalizedProduct_zero_right (x : mappingHomology k m F G) (y : normalizedHom k E F) :
    normalizedProduct k m 0 E F G x y = normalizedPre k m E F G y x := by
  cases m with
  | zero =>
    have h := normalizedActions_zero k y (normalizedId k G) x
    rw [normalizedActions_apply, normalizedPost_id, normalizedComp_id] at h
    exact (normalizedProduct_zero_zero k x y).trans h.symm
  | succ m =>
    obtain ⟨f, rfl⟩ := mappingClass_surjective k E F y
    obtain ⟨g, hg⟩ := (KQ).map_surjective (gradedHomEquiv k F G (m + 1) x)
    unfold normalizedProduct
    apply (gradedHomEquiv k E G (m + 1)).injective
    have h := gradedHomEquiv_product_map k (Nat.add_zero (m + 1)) x (mappingClass k E F f) g
      (ShiftedHom.mk₀ (0 : ℤ) rfl f) hg.symm (gradedHomEquiv_mappingClass k f)
    rw [h]
    refine (congrArg (KQ).map (ShiftedHom.mk₀_comp (0 : ℤ) rfl f
      (Z := G) (a := -((m + 1 : ℕ) : ℤ)) g)).trans ?_
    rw [(KQ).map_comp, gradedHomEquiv_succ,
      normalizedShiftedHomEquiv_pre, normalizedHomotopyEquiv_mappingClass, hg]
    rfl

/-- A degree-zero outer factor acts by the published target action. -/
theorem normalizedProduct_zero_left (x : normalizedHom k F G) (y : mappingHomology k n E F) :
    normalizedProductOfEq k (Nat.zero_add n) E F G x y = normalizedPost k n E F G y x := by
  cases n with
  | zero =>
    have h := normalizedActions_zero k (normalizedId k E) x y
    rw [normalizedActions_apply, normalizedPre_id, normalizedId_comp] at h
    exact (normalizedProduct_zero_zero k x y).trans h.symm
  | succ n =>
    obtain ⟨g, rfl⟩ := mappingClass_surjective k F G x
    obtain ⟨f, hf⟩ := (KQ).map_surjective (gradedHomEquiv k E F (n + 1) y)
    apply (gradedHomEquiv k E G (n + 1)).injective
    refine (gradedHomEquiv_product_map k (Nat.zero_add (n + 1)) _ y _ f
      (gradedHomEquiv_mappingClass k g) hf.symm).trans ?_
    refine (congrArg (KQ).map (ShiftedHom.comp_mk₀ (X := E) (Y := F)
      (a := -((n + 1 : ℕ) : ℤ)) f (0 : ℤ) rfl g)).trans ?_
    rw [(KQ).map_comp, gradedHomEquiv_succ,
      normalizedShiftedHomEquiv_post, normalizedHomotopyEquiv_mappingClass,
      homotopyShiftClass_map, hf]
    rfl

@[simp]
theorem normalizedProduct_id (x : mappingHomology k m F G) :
    normalizedProduct k m 0 F F G x (normalizedId k F) = x := by
  rw [normalizedProduct_zero_right, normalizedPre_id]

@[simp]
theorem normalizedId_product (y : mappingHomology k n E F) :
    normalizedProductOfEq k (Nat.zero_add n) E F F (normalizedId k F) y = y := by
  rw [normalizedProduct_zero_left, normalizedPost_id]

end GLCFoundations
