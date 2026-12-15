import GLCMappingProduct

/-!
# The graded category of normalized mapping homology

An outer map of degree m composed with an inner map of degree n has degree m + n.
The explicit output degree lets us reindex by associativity without transporting
module elements by hand. The ordinary category of homogeneous arrows retains
their degree tags, including on zero elements. Its degree-zero part is linear.
-/

open CategoryTheory ComplexShape
set_option warningAsError true

noncomputable section
universe u v

namespace GLCFoundations

/-- Nonnegatively graded linear category on a specified type of objects.
The operation takes the outer arrow first, as in shifted Hom composition. -/
structure NatGradedCategory (k : Type u) [Field k] (C : Type v) where
  hom : ℕ → C → C → ModuleCat.{u} k
  id : (X : C) → hom 0 X X
  product : ∀ {m n r : ℕ}, m + n = r → (X Y Z : C) →
    hom m Y Z →ₗ[k] hom n X Y →ₗ[k] hom r X Z
  product_id : ∀ {m : ℕ} {X Y : C} (f : hom m X Y),
    product (Nat.add_zero m) X X Y f (id X) = f
  id_product : ∀ {n : ℕ} {X Y : C} (f : hom n X Y),
    product (Nat.zero_add n) X Y Y (id Y) f = f
  assoc : ∀ {m n p : ℕ} {X Y Z W : C} (h : hom m Z W) (g : hom n Y Z) (f : hom p X Y),
    product (Nat.add_assoc m n p) X Y W (product (m := m) (n := n) rfl Y Z W h g) f =
      product (m := m) (n := n + p) rfl X Z W h (product (m := n) (n := p) rfl X Y Z g f)

namespace NatGradedCategory

variable {k : Type u} [Field k] {C : Type v} (D : NatGradedCategory k C)

/-- Objects for the ordinary category whose arrows are tagged homogeneous maps. -/
structure Homogeneous (D : NatGradedCategory k C) where
  obj : C

/-- Objects for the ordinary linear category of degree-zero maps. -/
structure DegreeZero (D : NatGradedCategory k C) where
  obj : C

private theorem tag_product {m n r : ℕ} (e : m + n = r) {X Y Z : C}
    (g : D.hom m Y Z) (f : D.hom n X Y) :
    (⟨m + n, D.product (m := m) (n := n) rfl X Y Z g f⟩ : Σ i, D.hom i X Z) =
      ⟨r, D.product e X Y Z g f⟩ := by
  subst r
  rfl

instance homogeneousCategory : Category.{u} D.Homogeneous where
  Hom X Y := Σ i, D.hom i X.obj Y.obj
  id X := ⟨0, D.id X.obj⟩
  comp {X Y Z} f g := ⟨g.1 + f.1, D.product (m := g.1) (n := f.1) rfl X.obj Y.obj Z.obj g.2 f.2⟩
  id_comp := by
    rintro X Y ⟨m, f⟩
    exact congrArg (Sigma.mk m) (D.product_id f)
  comp_id := by
    rintro X Y ⟨n, f⟩
    exact (D.tag_product (Nat.zero_add n) (D.id Y.obj) f).trans
      (congrArg (Sigma.mk n) (D.id_product f))
  assoc := by
    rintro X Y Z W ⟨p, f⟩ ⟨n, g⟩ ⟨m, h⟩
    exact ((D.tag_product (Nat.add_assoc m n p)
      (D.product (m := m) (n := n) rfl Y.obj Z.obj W.obj h g) f).trans
        (congrArg (Sigma.mk (m + (n + p))) (D.assoc h g f))).symm

/-- Forget the value of a homogeneous arrow and retain its degree. -/
def degree {X Y : D.Homogeneous} (f : X ⟶ Y) : ℕ := f.1

@[simp]
theorem degree_comp {X Y Z : D.Homogeneous} (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.degree (f ≫ g) = D.degree g + D.degree f := rfl

/-- Regard an element of one graded piece as a homogeneous arrow. -/
def arrow (X Y : D.Homogeneous) (n : ℕ) (f : D.hom n X.obj Y.obj) : X ⟶ Y := ⟨n, f⟩

@[simp]
theorem degree_arrow (X Y : D.Homogeneous) (n : ℕ) (f : D.hom n X.obj Y.obj) :
    D.degree (D.arrow X Y n f) = n := rfl

@[simp]
theorem degree_id (X : D.Homogeneous) : D.degree (𝟙 X) = 0 := rfl

theorem arrow_comp (X Y Z : D.Homogeneous) (m n : ℕ)
    (g : D.hom m Y.obj Z.obj) (f : D.hom n X.obj Y.obj) :
    D.arrow X Y n f ≫ D.arrow Y Z m g =
      D.arrow X Z (m + n) (D.product (m := m) (n := n) rfl X.obj Y.obj Z.obj g f) := rfl

instance zeroCategory : Category.{u} D.DegreeZero where
  Hom X Y := D.hom 0 X.obj Y.obj
  id X := D.id X.obj
  comp {X Y Z} f g := D.product (m := 0) (n := 0) rfl X.obj Y.obj Z.obj g f
  id_comp := fun f => D.product_id f
  comp_id := fun f => D.id_product f
  assoc := fun f g h => (D.assoc h g f).symm

instance zeroPreadditive : Preadditive D.DegreeZero where
  homGroup X Y := inferInstanceAs (AddCommGroup (D.hom 0 X.obj Y.obj))
  add_comp X Y Z f f' g :=
    (D.product (m := 0) (n := 0) rfl X.obj Y.obj Z.obj g).map_add f f'
  comp_add X Y Z f g g' :=
    LinearMap.congr_fun ((D.product (m := 0) (n := 0) rfl X.obj Y.obj Z.obj).map_add g g') f

instance zeroLinear : Linear k D.DegreeZero where
  homModule X Y := inferInstanceAs (Module k (D.hom 0 X.obj Y.obj))
  smul_comp X Y Z r f g :=
    (D.product (m := 0) (n := 0) rfl X.obj Y.obj Z.obj g).map_smul r f
  comp_smul X Y Z f r g :=
    LinearMap.congr_fun ((D.product (m := 0) (n := 0) rfl X.obj Y.obj Z.obj).map_smul r g) f

/-- Tag each degree-zero arrow with degree zero. -/
def inclusion : D.DegreeZero ⥤ D.Homogeneous where
  obj X := ⟨X.obj⟩
  map f := ⟨0, f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance inclusion_faithful : D.inclusion.Faithful where
  map_injective := fun h => (Sigma.mk.inj h).2.eq

theorem in_image_iff {X Y : D.DegreeZero} (f : D.inclusion.obj X ⟶ D.inclusion.obj Y) :
    (∃ g : X ⟶ Y, D.inclusion.map g = f) ↔ D.degree f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · rcases f with ⟨i, f⟩
    change i = 0 → _
    rintro rfl
    exact ⟨f, rfl⟩

end NatGradedCategory

variable (k : Type u) [Field k] (A : Type v) [Category.{u} A] [Preadditive A] [Linear k A]

/-- The graded category of normalized mapping homology on cochain complexes. -/
def mappingGraded : NatGradedCategory k (CochainComplex A ℤ) where
  hom := mappingHomology k
  id := normalizedId k
  product := normalizedProductOfEq k
  product_id := fun f => normalizedProduct_id k f
  id_product := fun f => normalizedId_product k f
  assoc := fun h g f => normalizedProduct_assoc k h g f

namespace MappingGraded

local notation "D" => mappingGraded k A

/-- The identity on normalized classes, from the degree-zero category built with
graded multiplication to the original category built by homotopy comparison. -/
def toHZero : (D).DegreeZero ⥤ MappingHZero k A where
  obj X := ⟨X.obj⟩
  map f := f
  map_id _ := rfl
  map_comp f g := normalizedProduct_zero_zero k g f

instance toHZero_additive : (toHZero k A).Additive where
  map_add := by intros; rfl

instance toHZero_linear : (toHZero k A).Linear k where
  map_smul := by intros; rfl

instance toHZero_full : (toHZero k A).Full where
  map_surjective := fun f => ⟨f, rfl⟩

instance toHZero_faithful : (toHZero k A).Faithful where
  map_injective := fun h => h

instance toHZero_essSurj : (toHZero k A).EssSurj where
  mem_essImage X := ⟨⟨X.complex⟩, ⟨Iso.refl X⟩⟩

instance toHZero_isEquivalence : (toHZero k A).IsEquivalence where

/-- The degree-zero subcategory recovers the existing linear H₀ category. -/
def hZeroEquivalence : (D).DegreeZero ≌ MappingHZero k A := (toHZero k A).asEquivalence

/-- On every arrow the comparison is the original unshifted linear equivalence. -/
theorem comparison_map {X Y : (D).DegreeZero} (f : X ⟶ Y) :
    (MappingHZero.comparison k).map ((toHZero k A).map f) =
      normalizedHomotopyEquiv k X.obj Y.obj f := rfl

/-- The class of a chain map goes to its ordinary homotopy class. -/
theorem comparison_mappingClass (X Y : (D).DegreeZero) (f : X.obj ⟶ Y.obj) :
    (MappingHZero.comparison k).map
        ((toHZero k A).map (X := X) (Y := Y) (mappingClass k X.obj Y.obj f)) =
      (HomotopyCategory.quotient A (up ℤ)).map f :=
  normalizedHomotopyEquiv_mappingClass k f

/-- The graded comparison inserts precisely the inverse zero shift. -/
theorem comparison_shift_zero {X Y : (D).DegreeZero} (f : X ⟶ Y) :
    gradedHomEquiv k X.obj Y.obj 0 f =
      (MappingHZero.comparison k).map ((toHZero k A).map f) ≫
        (HomotopyCategory.quotient A (up ℤ)).map
          ((shiftFunctorZero' _ (0 : ℤ) rfl).inv.app Y.obj) := by
  rw [comparison_map, gradedHomEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp]
  rfl

end MappingGraded

end GLCFoundations
