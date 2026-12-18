import GLCSpaceBridgeFinite
import GLCSpaceBridgeProduct
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

open MonoidalCategory
open Spaces.Straight (Hom)
open PathExtension (endpoint)
local notation "timeI" => EndpointPath.I
variable {K L : SSet.{u}} {F : J ⥤ SSet.{u}} {z : Cocone F} [IsFiltered J]

/-- Descend an entire simplicial homotopy between stage maps.
The two endpoint equalities are imposed simultaneously. -/
theorem lift_path (h : IsColimit z) (a : Finite (Cell K)) {i : J}
    (f g : K ⟶ F.obj i) (H : K ⊗ timeI ⟶ z.pt)
    (l : endpoint _ 0 ≫ H = f ≫ z.ι.app i) (r : endpoint _ 1 ≫ H = g ≫ z.ι.app i) :
    ∃ j, ∃ p : i ⟶ j, ∃ w : K ⊗ timeI ⟶ F.obj j, endpoint _ 0 ≫ w = f ≫ F.map p ∧
      endpoint _ 1 ≫ w = g ≫ F.map p ∧ w ≫ z.ι.app j = H := by
  obtain ⟨j,p,w,e,b⟩ := relative h a (smallProduct a (simplex 1)) (endpoint K 0) f H l.symm
  obtain ⟨m,u,t⟩ := eventual h a (endpoint K 1 ≫ w) (g ≫ F.map p)
    (by rw [assoc,assoc,z.w,b,r])
  refine ⟨m,p ≫ u,w ≫ F.map u,?_,?_,by rw [assoc,z.w,b]⟩
  · rw [← assoc,e,assoc,Functor.map_comp]
  simpa only [assoc,Functor.map_comp] using t

theorem meet_path (h : IsColimit z) (a : Finite (Cell K)) {i j : J}
    (f : K ⟶ F.obj i) (g : K ⟶ F.obj j) (e : Hom (f ≫ z.ι.app i) (g ≫ z.ι.app j)) :
    ∃ l, ∃ (p : i ⟶ l) (q : j ⟶ l), Hom (f ≫ F.map p) (g ≫ F.map q) := by
  obtain ⟨m,x,y,_⟩ := IsFilteredOrEmpty.cocone_objs i j
  obtain ⟨H,r,s⟩ := e
  obtain ⟨l,b,w,u,v,_⟩ := lift_path h a (f ≫ F.map x) (g ≫ F.map y) H
    (by rw [assoc,z.w,r]) (by rw [assoc,z.w,s])
  exact ⟨l,x ≫ b,y ≫ b,w,by rw [u,assoc,Functor.map_comp],by rw [v,assoc,Functor.map_comp]⟩

end GLCFoundations.FilteredField.SpaceBridge
