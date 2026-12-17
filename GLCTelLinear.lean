import GLCTelFlat
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
variable {f : X ⟶ Y}
open scoped ZeroObject

abbrev el (X Y : Ch k) (t : SimplexCategoryᵒᵖ) := (mappingModule k X Y).obj t

def minus (x y : (sHom X Y).obj t) : (sHom X Y).obj t :=
  (show el X Y t from x) - (show el X Y t from y)

def nilAt (X Y : Ch k) (t : SimplexCategoryᵒᵖ) : (sHom X Y).obj t := (0 : el X Y t)

theorem comp_minus (x y : (sHom X Y).obj t) (z : (sHom Y Z).obj t) :
    (sHomComp X Y Z).app t (minus x y,z) =
      minus ((sHomComp X Y Z).app t (x,z)) ((sHomComp X Y Z).app t (y,z)) := by
  change composeSimplex k X Y Z (n := t.unop.len) z
    ((show el X Y t from x) - (show el X Y t from y)) =
    composeSimplex k X Y Z (n := t.unop.len) z x - composeSimplex k X Y Z (n := t.unop.len) z y
  rw [composeSimplex,TensorProduct.tmul_sub,map_sub]
  rfl

theorem comp_nil (z : (sHom Y Z).obj t) :
    (sHomComp X Y Z).app t (nilAt X Y t,z) = nilAt X Z t := by
  change composeSimplex k X Y Z (n := t.unop.len) z 0 = 0
  rw [composeSimplex,TensorProduct.tmul_zero,map_zero]

theorem pre_minus (f : X ⟶ Y) (x y : (sHom Y Z).obj t) :
    (pre f Z).app t (minus x y) = minus ((pre f Z).app t x) ((pre f Z).app t y) :=
  map_sub (SignedSpan.res k Z f t) (show el Y Z t from x) (show el Y Z t from y)

theorem cancel (x y : (sHom X Y).obj t) : minus x (minus x y) = y :=
  sub_sub_cancel (show el X Y t from x) (show el X Y t from y)

theorem minus_nil (x : (sHom X Y).obj t) : minus x (nilAt X Y t) = x :=
  sub_zero (show el X Y t from x)

theorem minus_self (x : (sHom X Y).obj t) : minus x x = nilAt X Y t :=
  sub_self (show el X Y t from x)

def emptyMap (K : SSet.{u}) (X Y : Ch k) : K ⟶ sHom X Y where
  app t _ := nilAt X Y t
  naturality t s θ := by
    funext _
    exact (map_zero ((mappingModule k X Y).map θ).hom).symm

def blank (a : (ambient k) _⦋n⦌) (X : Ch k) : Port a X where
  run _ := emptyMap _ _ _
  law := fun _ _ => (comp_nil _).symm

def emptyFilm (a : (ambient k) _⦋n⦌) (X : Ch k) : Film a X where
  run _ := emptyMap _ _ _
  law := fun _ _ => (comp_nil _).symm

namespace Film

def sub (z w : Film a X) : Film a X where
  run i := {
    app t b := minus ((z.run i).app t b) ((w.run i).app t b)
    naturality t s θ := by
      funext b
      change minus ((z.run i).app s _) ((w.run i).app s _) = _
      rw [show (z.run i).app s ((link (bump i)).map θ b) = _ from
        congrFun ((z.run i).naturality θ) b]
      exact (congrArg (minus _) (congrFun ((w.run i).naturality θ) b)).trans
        (map_sub ((mappingModule k X (atPt a i)).map θ).hom _ _).symm }
  law := by
    intro i j t b c
    dsimp only
    rw [z.law,w.law,comp_minus]

def via (f : X ⟶ Y) (z : Film a Y) : Film a X where
  run i := z.run i ≫ pre f _
  law := by
    intro i j t b c
    change (pre f _).app t ((z.run j).app t (Right.join b (upPath c))) = _
    rw [z.law,pre_comp]
    rfl

variable {J : Type u} (F : J → Ch k)
def gather (p : ∀ j, Film a (F j)) : Film a (total F) where
  run i := merge F _ (fun j => (p j).run i)
  law := by
    intro i j t b c
    apply detect F _ (t := t)
    intro l
    dsimp only
    rw [merge_pre,pre_comp,merge_pre,(p l).law]
end Film

end GLCFoundations.FieldStages.Weights.Telescope
