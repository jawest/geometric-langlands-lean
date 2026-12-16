import GLCFlagChains
/-!
# A natural simplicial retraction for targets in simplicial modules

Full faithfulness of normalization turns signed integration into a
simplicial map. Its input consists of all compatible path-cube families.
The retraction commutes with every simplicial linear map of the targets.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Right.Integration
open AlexanderWhitney SimplicialModule PathPrism

variable {k : Type u} [Field k] {S T : SSet.{u}}
  (X : SimplicialObject (ModuleCat.{u} k)) {Y : SimplicialObject (ModuleCat.{u} k)}

private abbrev freeMap (f : S ⟶ T) : free k S ⟶ free k T :=
  CategoryTheory.whiskerRight f (ModuleCat.free k)

private theorem freeMap_apply (f : S ⟶ T) (t : SimplexCategoryᵒᵖ) (x : S.obj t) :
    ((freeMap (k := k) f).app t).hom (ModuleCat.freeMk x) = ModuleCat.freeMk (f.app t x) :=
  ModuleCat.free_map_apply (R := k) (f.app t) x

private theorem natural_degree (f : X ⟶ Y) (n : ℕ) :
    (freeMap (flagsMap (underlyingMap f))).app (op ⦋n⦌) ≫ degree Y n =
      degree X n ≫ f.app (op ⦋n⦌) := by
  apply ModuleCat.free_hom_ext
  intro z
  change (degree Y n).hom
    (((freeMap (k := k) (flagsMap (underlyingMap f))).app (op ⦋n⦌)).hom (ModuleCat.freeMk z)) =
    (f.app (op ⦋n⦌)).hom ((degree X n).hom (ModuleCat.freeMk z))
  rw [freeMap_apply, degree_apply, degree_apply, evaluate_map]

theorem integrate_natural (f : X ⟶ Y) :
    (normalizedMooreComplex _).map (freeMap (flagsMap (underlyingMap f))) ≫ integrate Y =
      integrate X ≫ (normalizedMooreComplex _).map f := by
  ext1 n
  simp only [HomologicalComplex.comp_f, integrate]
  rw [← Category.assoc, PathExtension.include_natural, Category.assoc,
    ← Category.assoc _ (degree Y n), natural_degree, Category.assoc, project_naturality,
    Category.assoc, Category.assoc]

private theorem on_generator (n : ℕ) :
    (freeMap (embed (underlying X))).app (op ⦋n⦌) ≫ degree X n ≫ project X n =
      (linear (𝟙 (underlying X))).app (op ⦋n⦌) ≫ project X n := by
  apply ModuleCat.free_hom_ext
  intro x
  change (project X n).hom ((degree X n).hom
    (((freeMap (k := k) (embed (underlying X))).app (op ⦋n⦌)).hom (ModuleCat.freeMk x))) =
    (project X n).hom (ModuleCat.freeDesc (M := X _⦋n⦌)
      (fun a : (underlying X) _⦋n⦌ => a) (ModuleCat.freeMk x))
  rw [freeMap_apply, degree_apply, ModuleCat.freeDesc_apply]
  exact evaluate_embed X x

theorem integrate_embed :
    (normalizedMooreComplex _).map (freeMap (embed (underlying X))) ≫ integrate X =
      (normalizedMooreComplex _).map (linear (𝟙 (underlying X))) := by
  ext1 n
  simp only [HomologicalComplex.comp_f, integrate]
  rw [← Category.assoc, PathExtension.include_natural, Category.assoc, on_generator,
    project_naturality, ← Category.assoc, includeN_project, Category.id_comp]

private abbrev N := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).functor

def linearRetraction : source X ⟶ X := N.preimage (integrate X)

theorem linearRetraction_normalized :
    (normalizedMooreComplex _).map (linearRetraction X) = integrate X :=
  N.map_preimage (integrate X)

theorem linearRetraction_map (f : X ⟶ Y) :
    freeMap (flagsMap (underlyingMap f)) ≫ linearRetraction Y = linearRetraction X ≫ f := by
  apply (N (k := k)).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    linearRetraction, linearRetraction, CategoryTheory.Functor.map_preimage,
    CategoryTheory.Functor.map_preimage]
  exact integrate_natural X f

theorem linearRetraction_embed :
    freeMap (embed (underlying X)) ≫ linearRetraction X = linear (𝟙 (underlying X)) := by
  apply (N (k := k)).map_injective
  rw [CategoryTheory.Functor.map_comp, linearRetraction, CategoryTheory.Functor.map_preimage]
  exact integrate_embed X

def retract : flags (underlying X) ⟶ underlying X :=
  generators k _ ≫ underlyingMap (linearRetraction X)

private theorem generator_map (a : S ⟶ T) :
    a ≫ generators k T = generators k S ≫ underlyingMap (freeMap a) := by
  apply NatTrans.ext
  funext t x
  exact (freeMap_apply a t x).symm

theorem embed_retract : embed (underlying X) ≫ retract X = 𝟙 _ := by
  rw [retract, ← Category.assoc, generator_map, Category.assoc]
  change generators k _ ≫ underlyingMap (freeMap (embed (underlying X)) ≫ linearRetraction X) = _
  rw [linearRetraction_embed, generators_linear]

theorem retract_natural (f : X ⟶ Y) :
    flagsMap (underlyingMap f) ≫ retract Y = retract X ≫ underlyingMap f := by
  rw [retract, retract, ← Category.assoc, generator_map, Category.assoc, Category.assoc]
  change generators k _ ≫ underlyingMap (freeMap (flagsMap (underlyingMap f)) ≫ linearRetraction Y) =
    generators k _ ≫ underlyingMap (linearRetraction X ≫ f)
  rw [linearRetraction_map]

end GLCFoundations.CoherentNerve.Right.Integration
