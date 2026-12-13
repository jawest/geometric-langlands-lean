import GLCMappingHZero
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The linear category of normalized degree-zero mapping classes

Transport bilinear composition along the canonical homotopy comparison.
On representatives the operation takes the class of the composite chain map.
This constructs an ordinary linear category. Composition of higher simplices
is outside the construction.
-/

open CategoryTheory Simplicial
set_option warningAsError true

noncomputable section

universe u v

namespace GLCFoundations

open Moore

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] {E F G H : CochainComplex A ℤ}

local notation "KQ" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

/-- Use the actual normalized homology module as the space of arrows. -/
abbrev normalizedHom (F G : CochainComplex A ℤ) : ModuleCat.{u} k :=
  (Abelian.DoldKan.N.obj (mappingModule k F G)).homology 0

/-- The vertex class corresponding to a chain map. -/
def mappingClass (F G : CochainComplex A ℤ) : (F ⟶ G) →ₗ[k] normalizedHom k F G :=
  (vertexClass (mappingModule k F G)).comp (vertexHomEquiv k F G).symm.toLinearMap

@[simp]
theorem mappingClass_vertex (x : (mappingModule k F G) _⦋0⦌) :
    mappingClass k F G (vertexHomEquiv k F G x) = vertexClass (mappingModule k F G) x :=
  congrArg (vertexClass _) ((vertexHomEquiv k F G).symm_apply_apply x)

@[simp]
theorem normalizedHomotopyEquiv_mappingClass (f : F ⟶ G) :
    normalizedHomotopyEquiv k F G (mappingClass k F G f) = (KQ).map f := by
  change normalizedHomotopyEquiv k F G
    (vertexClass (mappingModule k F G) ((vertexHomEquiv k F G).symm f)) = _
  rw [normalizedHomotopyEquiv_vertex, LinearEquiv.apply_symm_apply]

/-- The identity is represented by the vertex of the identity chain map. -/
def normalizedId (F : CochainComplex A ℤ) : normalizedHom k F F :=
  mappingClass k F F (𝟙 F)

/-- Transport the bilinear composition of the homotopy category to normalized H₀. -/
def normalizedComp (F G H : CochainComplex A ℤ) :
    normalizedHom k F G →ₗ[k] normalizedHom k G H →ₗ[k] normalizedHom k F H :=
  ((Linear.comp (S := k) ((KQ).obj F) ((KQ).obj G) ((KQ).obj H)).compl₁₂
    (normalizedHomotopyEquiv k F G).toLinearMap
    (normalizedHomotopyEquiv k G H).toLinearMap).compr₂
      (normalizedHomotopyEquiv k F H).symm.toLinearMap

@[simp]
theorem normalizedHomotopyEquiv_id (F : CochainComplex A ℤ) :
    normalizedHomotopyEquiv k F F (normalizedId k F) = 𝟙 ((KQ).obj F) := by
  rw [normalizedId, normalizedHomotopyEquiv_mappingClass, (KQ).map_id]

@[simp]
theorem normalizedHomotopyEquiv_comp (x : normalizedHom k F G) (y : normalizedHom k G H) :
    normalizedHomotopyEquiv k F H (normalizedComp k F G H x y) =
      normalizedHomotopyEquiv k F G x ≫ normalizedHomotopyEquiv k G H y :=
  (normalizedHomotopyEquiv k F H).apply_symm_apply _

theorem normalizedComp_mappingClass (f : F ⟶ G) (g : G ⟶ H) :
    normalizedComp k F G H (mappingClass k F G f) (mappingClass k G H g) =
      mappingClass k F H (f ≫ g) := by
  apply (normalizedHomotopyEquiv k F H).injective
  rw [normalizedHomotopyEquiv_comp, normalizedHomotopyEquiv_mappingClass,
    normalizedHomotopyEquiv_mappingClass, normalizedHomotopyEquiv_mappingClass, Functor.map_comp]

/-- Compose any representatives by composing their chain maps and taking the vertex class. -/
theorem normalizedComp_vertex (x : (mappingModule k F G) _⦋0⦌) (y : (mappingModule k G H) _⦋0⦌) :
    normalizedComp k F G H (vertexClass (mappingModule k F G) x)
      (vertexClass (mappingModule k G H) y) =
    mappingClass k F H (vertexHomEquiv k F G x ≫ vertexHomEquiv k G H y) := by
  rw [← normalizedComp_mappingClass, mappingClass_vertex, mappingClass_vertex]

/-- Changing either or both representatives preserves the resulting class. -/
theorem mappingClass_comp_congr {x x' : (mappingModule k F G) _⦋0⦌}
    {y y' : (mappingModule k G H) _⦋0⦌}
    (hx : vertexClass (mappingModule k F G) x = vertexClass (mappingModule k F G) x')
    (hy : vertexClass (mappingModule k G H) y = vertexClass (mappingModule k G H) y') :
    mappingClass k F H (vertexHomEquiv k F G x ≫ vertexHomEquiv k G H y) =
      mappingClass k F H (vertexHomEquiv k F G x' ≫ vertexHomEquiv k G H y') := by
  rw [← normalizedComp_vertex, ← normalizedComp_vertex, hx, hy]

@[simp]
theorem normalizedId_comp (x : normalizedHom k F G) :
    normalizedComp k F F G (normalizedId k F) x = x := by
  apply (normalizedHomotopyEquiv k F G).injective
  rw [normalizedHomotopyEquiv_comp, normalizedHomotopyEquiv_id, Category.id_comp]

@[simp]
theorem normalizedComp_id (x : normalizedHom k F G) :
    normalizedComp k F G G x (normalizedId k G) = x := by
  apply (normalizedHomotopyEquiv k F G).injective
  rw [normalizedHomotopyEquiv_comp, normalizedHomotopyEquiv_id, Category.comp_id]

theorem normalizedComp_assoc (x : normalizedHom k E F) (y : normalizedHom k F G)
    (z : normalizedHom k G H) :
    normalizedComp k E G H (normalizedComp k E F G x y) z =
      normalizedComp k E F H x (normalizedComp k F G H y z) := by
  apply (normalizedHomotopyEquiv k E H).injective
  simp only [normalizedHomotopyEquiv_comp, Category.assoc]

/-- The existing simplicial action on normalized H₀ agrees with composing on both sides. -/
theorem normalizedComp_action (a : E ⟶ F) (b : G ⟶ H) (z : normalizedHom k F G) :
    (HomologicalComplex.homologyMap
      (Abelian.DoldKan.N.map ((simplicialMapping k).map (a.op, b))) 0).hom z =
      normalizedComp k E F H (mappingClass k E F a)
        (normalizedComp k F G H z (mappingClass k G H b)) := by
  apply (normalizedHomotopyEquiv k E H).injective
  rw [normalizedHomotopyEquiv_naturality, normalizedHomotopyEquiv_comp,
    normalizedHomotopyEquiv_comp, normalizedHomotopyEquiv_mappingClass,
    normalizedHomotopyEquiv_mappingClass]

/-- A copy of the complexes whose arrows are actual normalized H₀ classes. -/
structure MappingHZero (k : Type u) (A : Type v) [Category.{u} A] [Preadditive A] where
  complex : CochainComplex A ℤ

namespace MappingHZero

instance category : Category.{u} (MappingHZero k A) where
  Hom F G := normalizedHom k F.complex G.complex
  id F := normalizedId k F.complex
  comp {F G H} f g := normalizedComp k F.complex G.complex H.complex f g
  id_comp := fun f => normalizedId_comp k f
  comp_id := fun f => normalizedComp_id k f
  assoc := fun f g h => normalizedComp_assoc k f g h

instance preadditive : Preadditive (MappingHZero k A) where
  homGroup F G := inferInstanceAs (AddCommGroup (normalizedHom k F.complex G.complex))
  add_comp F G H f f' g :=
    LinearMap.congr_fun ((normalizedComp k F.complex G.complex H.complex).map_add f f') g
  comp_add F G H f g g' := (normalizedComp k F.complex G.complex H.complex f).map_add g g'

instance linear : Linear k (MappingHZero k A) where
  homModule F G := inferInstanceAs (Module k (normalizedHom k F.complex G.complex))
  smul_comp F G H r f g :=
    LinearMap.congr_fun ((normalizedComp k F.complex G.complex H.complex).map_smul r f) g
  comp_smul F G H f r g := (normalizedComp k F.complex G.complex H.complex f).map_smul r g

/-- On arrows this is exactly the canonical normalized H₀ comparison. -/
def comparison : MappingHZero k A ⥤ HomotopyCategory A (ComplexShape.up ℤ) where
  obj F := (KQ).obj F.complex
  map {F G} := normalizedHomotopyEquiv k F.complex G.complex
  map_id F := normalizedHomotopyEquiv_id k F.complex
  map_comp f g := normalizedHomotopyEquiv_comp k f g

instance comparison_additive : (comparison (A := A) k).Additive where
  map_add {F G f g} := map_add (normalizedHomotopyEquiv k F.complex G.complex) f g

instance comparison_linear : (comparison (A := A) k).Linear k where
  map_smul {F G} f r := map_smul (normalizedHomotopyEquiv k F.complex G.complex) r f

instance comparison_full : (comparison (A := A) k).Full where
  map_surjective {F G} := (normalizedHomotopyEquiv k F.complex G.complex).surjective

instance comparison_faithful : (comparison (A := A) k).Faithful where
  map_injective {F G} := (normalizedHomotopyEquiv k F.complex G.complex).injective

instance comparison_essSurj : (comparison (A := A) k).EssSurj where
  mem_essImage X := by
    obtain ⟨F, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    exact ⟨⟨F⟩, ⟨Iso.refl _⟩⟩

instance comparison_isEquivalence : (comparison (A := A) k).IsEquivalence where

/-- The category of normalized mapping classes is equivalent to the homotopy category. -/
def equivalence : MappingHZero k A ≌ HomotopyCategory A (ComplexShape.up ℤ) :=
  (comparison k).asEquivalence

end MappingHZero

end GLCFoundations
