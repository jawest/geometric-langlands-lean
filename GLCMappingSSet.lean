import GLCMappingKan
import GLCMappingSimplicialAssoc
import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# From mapping modules to a simplicial category

Change base along the lax monoidal forgetful functor to simplicial sets.
The existing chain-map comparison on vertices identifies the underlying
ordinary category. Each enriched Hom is Kan.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations

open AlexanderWhitney

namespace SimplicialModule

variable (R : Type u) [CommRing R]

/-- Forget the module structure on each simplex. -/
def forgetToSSet : SimplicialObject (ModuleCat.{u} R) ⥤ SSet.{u} :=
  (CategoryTheory.whiskeringRight _ _ _).obj (forget (ModuleCat R))

/-- The tensor comparison uses pure tensors in each degree. -/
def tensorPair (X Y : SimplicialObject (ModuleCat.{u} R)) :
    underlying X ⊗ underlying Y ⟶ underlying (pointwise X Y) where
  app _ p := p.1 ⊗ₜ[R] p.2
  naturality _ _ _ := by funext p; rfl

/-- The unit comparison chooses the scalar one. -/
def scalarOne : 𝟙_ SSet.{u} ⟶ underlying (pointwiseUnit R) where
  app _ _ := (1 : R)
  naturality _ _ _ := rfl

instance forgetToSSetLax : (forgetToSSet R).LaxMonoidal where
  ε' := scalarOne R
  μ' := tensorPair R
  μ'_natural_left _ _ := by apply NatTrans.ext; funext t p; rfl
  μ'_natural_right _ _ := by apply NatTrans.ext; funext t p; rfl
  associativity' _ _ _ := by apply NatTrans.ext; funext t p; rfl
  left_unitality' X := by
    apply NatTrans.ext
    funext t p
    have h (x : X.obj t) : x = (1 : R) • x := (one_smul R x).symm
    exact h p.2
  right_unitality' X := by
    apply NatTrans.ext
    funext t p
    have h (x : X.obj t) : x = (1 : R) • x := (one_smul R x).symm
    exact h p.1

open Functor.LaxMonoidal

theorem forgetToSSet_tensor (X Y : SimplicialObject (ModuleCat.{u} R))
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (μ (forgetToSSet R) X Y).app (op ⦋n⦌) (x, y) = x ⊗ₜ[R] y := rfl

theorem forgetToSSet_unit (n : ℕ) :
    (ε (forgetToSSet R)).app (op ⦋n⦌) PUnit.unit = (1 : R) := rfl

end SimplicialModule

open SimplicialModule

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (E F G : CochainComplex A ℤ)

/-- Mathlib's change of enriching category applied to the mapping modules. -/
def mappingSSetEnrichment : EnrichedCategory SSet.{u} (CochainComplex A ℤ) := by
  letI := mappingEnrichment (A := A) k
  exact inferInstanceAs (EnrichedCategory SSet.{u}
    (TransportEnrichment (forgetToSSet k) (CochainComplex A ℤ)))

theorem mappingSSetEnrichment_hom :
    (mappingSSetEnrichment (A := A) k).Hom E F = underlying (mappingModule k E F) := rfl

theorem mappingSSetEnrichment_kan :
    SSet.KanComplex ((mappingSSetEnrichment (A := A) k).Hom E F) := mappingModule_kan k E F

theorem mappingSSetEnrichment_comp {n : ℕ}
    (f : (mappingModule k E F) _⦋n⦌) (g : (mappingModule k F G) _⦋n⦌) :
    ((mappingSSetEnrichment (A := A) k).comp E F G).app (op ⦋n⦌) (f, g) =
      composeSimplex k E F G g f :=
  mappingEnrichment_comp k E F G f g

theorem mappingSSetEnrichment_id (n : ℕ) :
    ((mappingSSetEnrichment (A := A) k).id E).app (op ⦋n⦌) PUnit.unit =
      identitySimplex k E n :=
  LinearMap.toSpanSingleton_one k _ (identitySimplex k E n)

/-- The chain-map comparison, expressed using maps from the simplicial unit. -/
def mappingUnitEquiv :
    (E ⟶ F) ≃ (𝟙_ SSet.{u} ⟶ underlying (mappingModule k E F)) :=
  (vertexHomEquiv k E F).symm.toEquiv.trans (SSet.unitHomEquiv (underlying (mappingModule k E F))).symm

theorem mappingUnitEquiv_vertex (f : E ⟶ F) :
    (mappingUnitEquiv k E F f).app (op ⦋0⦌) PUnit.unit = (vertexHomEquiv k E F).symm f :=
  (SSet.unitHomEquiv (underlying (mappingModule k E F))).apply_symm_apply ((vertexHomEquiv k E F).symm f)

theorem mappingUnitEquiv_id :
    mappingUnitEquiv k E E (𝟙 E) = (mappingSSetEnrichment k).id E := by
  apply NatTrans.ext
  funext t p
  exact (mappingSSetEnrichment_id k E t.unop.len).symm

theorem mappingUnitEquiv_comp (f : E ⟶ F) (g : F ⟶ G) :
    mappingUnitEquiv k E G (f ≫ g) = (λ_ (𝟙_ SSet.{u})).inv ≫
      (mappingUnitEquiv k E F f ⊗ mappingUnitEquiv k F G g) ≫
        (mappingSSetEnrichment k).comp E F G := by
  apply (SSet.unitHomEquiv (underlying (mappingModule k E G))).injective
  change (mappingUnitEquiv k E G (f ≫ g)).app (op ⦋0⦌) PUnit.unit =
    ((mappingSSetEnrichment k).comp E F G).app (op ⦋0⦌)
      ((mappingUnitEquiv k E F f).app (op ⦋0⦌) PUnit.unit,
       (mappingUnitEquiv k F G g).app (op ⦋0⦌) PUnit.unit)
  rw [mappingUnitEquiv_vertex, mappingUnitEquiv_vertex, mappingUnitEquiv_vertex,
    mappingSSetEnrichment_comp]
  apply (vertexHomEquiv k E G).injective
  rw [composeSimplex_vertex, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The simplicial category on the original ordinary category of complexes.
It is supplied explicitly so the field is a parameter of the construction. -/
def mappingSimplicialCategory : SimplicialCategory (CochainComplex A ℤ) where
  toEnrichedCategory := mappingSSetEnrichment k
  homEquiv := mappingUnitEquiv k _ _
  homEquiv_id E := mappingUnitEquiv_id k E
  homEquiv_comp f g := mappingUnitEquiv_comp k _ _ _ f g

/-- Each simplicial Hom of this category is a Kan complex. -/
theorem mappingSimplicialCategory_kan :
    letI := mappingSimplicialCategory (A := A) k
    SSet.KanComplex (SimplicialCategory.sHom E F) :=
  mappingSSetEnrichment_kan k E F

/-- The ordinary arrows correspond to vertices by the original chain-map comparison. -/
theorem mappingSimplicialCategory_vertex (f : E ⟶ F) :
    letI := mappingSimplicialCategory (A := A) k
    SimplicialCategory.homEquiv' E F f = (vertexHomEquiv k E F).symm f :=
  mappingUnitEquiv_vertex k E F f

/-- Mathlib's homotopy coherent nerve, as a simplicial set. -/
def mappingNerve : SSet.{max v u} :=
  letI := mappingSimplicialCategory (A := A) k
  SimplicialNerve (CochainComplex A ℤ)

section Vertices

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

private abbrev Point := SimplicialThickening (ULift.{u} (Fin 1))

private theorem point_unique (i j : Point.{u}) : i = j :=
  Subsingleton.elim (α := ULift.{u} (Fin 1)) i j

private theorem point_path_unique (i : Point.{u}) (x y : i ⟶ i) : x = y := by
  apply SimplicialThickening.hom_ext
  intro j
  rw [point_unique j i]
  exact iff_of_true x.left y.left

private theorem point_id_surjective (i : Point.{u}) (t : SimplexCategoryᵒᵖ) :
    Function.Surjective ((eId SSet.{u} i).app t) := by
  intro z
  refine ⟨PUnit.unit, ?_⟩
  refine CategoryTheory.Functor.ext (fun _ => point_path_unique i _ _) ?_
  intro _ _ _
  exact Subsingleton.elim _ _

private def constantVertex (Z : C) :
    EnrichedFunctor SSet.{u} Point.{u} C where
  obj _ := Z
  map _ _ := ChosenFiniteProducts.toUnit _ ≫ eId SSet Z
  map_id _ := by
    apply NatTrans.ext
    funext t x
    rfl
  map_comp _ _ _ := by
    apply NatTrans.ext
    funext t x
    exact (congrFun (NatTrans.congr_app (e_id_comp SSet Z Z) t)
      ((eId SSet Z).app t PUnit.unit)).symm

/-- A vertex is determined by the object at the unique index. -/
def simplicialNerveVertices : (SimplicialNerve C) _⦋0⦌ ≃ C where
  toFun F := F.obj (ULift.up (0 : Fin 1))
  invFun Z := constantVertex Z
  right_inv _ := rfl
  left_inv F := by
    refine EnrichedFunctor.ext _ ?_ ?_
    · intro i
      exact congrArg F.obj (point_unique _ i)
    · intro i j
      obtain rfl := point_unique i j
      have hi : i = (ULift.up (0 : Fin 1) : Point.{u}) := point_unique _ _
      subst i
      simp only [eqToHom_refl, Category.comp_id]
      apply NatTrans.ext
      funext t x
      obtain ⟨y, rfl⟩ := point_id_surjective _ _ x
      exact congrFun (NatTrans.congr_app (F.map_id _) t) y |>.symm

end Vertices

/-- The vertices of the mapping nerve are precisely the complexes. -/
def mappingNerveVertices : (mappingNerve (A := A) k) _⦋0⦌ ≃ CochainComplex A ℤ :=
  letI := mappingSimplicialCategory (A := A) k
  simplicialNerveVertices

end GLCFoundations
