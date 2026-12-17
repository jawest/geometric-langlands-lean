import GLCSumFlags
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)

def tuple : SSet.{u+1} where
  obj t := ∀ j, (rightMaps k T (F j)).obj t
  map θ z j := (rightMaps k T (F j)).map θ (z j)
  map_id _ := by funext x j;exact FunctorToTypes.map_id_apply _ _
  map_comp _ _ := by funext x j;exact FunctorToTypes.map_comp_apply _ _ _ _

def coord (j : J) : tuple F T ⟶ rightMaps k T (F j) where
  app _ z := z j
  naturality _ _ _ := rfl

def rightProduct : Fan (fun j => rightMaps k T (F j)) := Fan.mk (tuple F T) (coord F T)

def rightLimit : IsLimit (rightProduct F T) := by
  refine mkFanLimit _ (fun s =>
    { app := fun t x j => (s.proj j).app t x
      naturality := fun _ _ θ => by funext x j; exact congrFun ((s.proj j).naturality θ) x })
      (fun _ _ => rfl) ?_
  intro s m h
  apply NatTrans.ext
  funext t x j
  exact congrFun (NatTrans.congr_app (h j) t) x

def compare : rightMaps k T (total F) ⟶ tuple F T where
  app t x j := (project F T j).app t x
  naturality _ _ θ := by funext x j; exact congrFun ((project F T j).naturality θ) x

def rightIsoProduct : rightMaps k T (total F) ≅ tuple F T where
  hom := compare F T
  inv := {
    app _ := collect F T
    naturality := by
      intro t s θ
      funext z
      apply right_unique F T (t := s)
      intro j
      refine (collect_project F T ((tuple F T).map θ z) j).trans ?_
      refine Eq.trans ?_ (congrFun ((project F T j).naturality θ) (collect F T z)).symm
      exact congrArg ((rightMaps k T (F j)).map θ) (collect_project F T z j).symm }
  hom_inv_id := by
    apply NatTrans.ext
    funext t x
    exact right_unique F T (t := t) _ _ (collect_project F T ((compare F T).app t x))
  inv_hom_id := by
    apply NatTrans.ext
    funext t x j
    exact collect_project F T x j

theorem coordinates (j : J) : compare F T ≫ coord F T j = Right.whisker (inj F j) (𝟙 T) :=
  ConeTrack.rightRestrict_whisker k T (inj F j)

end GLCFoundations.FieldStages.Weights.Sums
