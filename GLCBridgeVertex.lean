import GLCBridgeKan
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open CoherentNerve
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open Cocones.Assembly
abbrev Extensible (X : SSet.{u}) :=
  Extends (ChosenFiniteProducts.toUnit X) PUnit.unit

theorem extensible [SSet.KanComplex X] (h : Reflection.contracts X) : Extensible X := by
  obtain ⟨c,H,h0,h1⟩ := h
  intro M A a _
  obtain ⟨w,_,e⟩ := forward A (ChosenFiniteProducts.toUnit M ≫ c) (a ▷ I ≫ H)
    (fun t x => congrFun (NatTrans.congr_app h0 t) (a.app t x))
  exact ⟨endpoint _ 1 ≫ w,fun _ _ => rfl,fun t x => (e t x (clock t 1)).trans
    (congrFun (NatTrans.congr_app h1 t) (a.app t x))⟩

def vertices (P : SSet.{u}) : P.Subcomplex where
  obj t z := ∃ x : P _⦋0⦌, Cylinder.point x t = z
  map := by
    rintro t s φ _ ⟨x,rfl⟩
    exact ⟨x,congrFun ((Cocones.Assembly.constant (𝟙_ SSet) x).naturality φ) PUnit.unit⟩

def firstVertex (z : P.obj t) : P _⦋0⦌ := P.map (SimplexCategory.const ⦋0⦌ t.unop 0).op z

theorem first_point (x : P _⦋0⦌) (t) : firstVertex (Cylinder.point x t) = x := by
  rw [firstVertex,Cylinder.point,← FunctorToTypes.map_comp_apply]
  exact point_zero x

def prescribed (v : P _⦋0⦌ → X _⦋0⦌) : (vertices P : SSet) ⟶ X where
  app t z := Cylinder.point (v (firstVertex z.val)) t
  naturality := by
    intro t s φ
    funext z
    obtain ⟨_,x,rfl⟩ := z
    have e := congrFun ((Cocones.Assembly.constant (𝟙_ SSet) x).naturality φ) PUnit.unit
    change Cylinder.point x s = P.map φ (Cylinder.point x t) at e
    change Cylinder.point (v (firstVertex (P.map φ (Cylinder.point x t)))) s =
      X.map φ (Cylinder.point (v (firstVertex (Cylinder.point x t))) t)
    rw [← e,first_point,first_point]
    exact congrFun ((Cocones.Assembly.constant (𝟙_ SSet) (v x)).naturality φ) PUnit.unit

theorem extend_vertices (h : Extensible X) (v : P _⦋0⦌ → X _⦋0⦌) :
    ∃ a : P ⟶ X, ∀ z, a.app (op ⦋0⦌) z = v z := by
  obtain ⟨a,_,e⟩ := h (vertices P) (prescribed v) (fun _ _ => rfl)
  refine ⟨a,fun z => ?_⟩
  have q := e (op ⦋0⦌) ⟨_,z,rfl⟩
  change a.app _ (Cylinder.point z _) = Cylinder.point (v (firstVertex (Cylinder.point z _))) _ at q
  erw [first_point,point_zero,point_zero] at q
  exact q

theorem any_hom (h : Extensible X) (a b : P ⟶ X) : Straight.Hom a b := by
  let m : Fin 2 → (P ⟶ X) := ![a,b]
  obtain ⟨w,_,e⟩ := h (Straight.Rim P) (Straight.ends m) (fun _ _ => rfl)
  have q (i) : endpoint P i ≫ w = m i := by
    refine Eq.trans ?_ (Straight.side_ends m i)
    exact NatTrans.ext (funext fun t => funext fun z => e t ((Straight.side P i).app t z))
  exact ⟨w,q 0,q 1⟩

end GLCFoundations.Spaces.Bridge
