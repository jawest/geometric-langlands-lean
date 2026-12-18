import GLCDiscardSetup
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open Spaces.Subsets (Word)
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}
variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z W : C} {D E : Finset J ⥤ C}
open EndpointPath (I)

abbrev comp (x : (sHom X Y).obj t) (y : (sHom Y Z).obj t) :=
  (sHomComp X Y Z).app t (x,y)

abbrev constAt (f : X ⟶ Y) (t : SimplexCategoryᵒᵖ) :=
  (eHomEquiv SSet f).app t PUnit.unit

theorem triple (x : (sHom X Y).obj t) (y : (sHom Y Z).obj t) (z : (sHom Z W).obj t) :
    comp (comp x y) z = comp x (comp y z) :=
  congrFun (NatTrans.congr_app (e_assoc SSet X Y Z W) t) (x,y,z)

theorem strict_pair (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp (constAt f t) (constAt g t) = constAt (f ≫ g) t := strictComp.symm

theorem first_id (x : (sHom X Y).obj t) :
    comp (constAt (𝟙 X) t) x = x := by
  rw [constAt,eHomEquiv_id]
  exact congrFun (NatTrans.congr_app (e_id_comp SSet X Y) t) x

/-- A path of transformations, strictly natural on all indexing arrows. -/
structure Movie (D E : Finset J ⥤ C) where
  step : ∀ s, I ⟶ sHom (D.obj s) (E.obj s)
  square : ∀ {s r} (f : s ⟶ r) {t} (x : I.obj t),
    comp (constAt (D.map f) t) ((step r).app t x) =
      comp ((step s).app t x) (constAt (E.map f) t)

def still (α : D ⟶ E) : Movie D E where
  step s := ChosenFiniteProducts.toUnit _ ≫ eHomEquiv SSet (α.app s)
  square := by
    intro s r f t x
    change comp _ (constAt (α.app r) t) = comp (constAt (α.app s) t) _
    rw [strict_pair,strict_pair,α.naturality]

abbrev getRow (c : Data D n) (i : V.{u} n) := (view c).atVertex i

theorem get_pull (c : Data D n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : V.{u} m)
    (u : (Right.leg l).obj t) (y : (link v).obj t) :
    ((getRow (c.pull θ) v).run s l).app t (u,y) =
      ((getRow c (act θ v)).run s l).app t (u,Spaces.Bridge.Cell.pushed θ y) := by
  have h := read_natural c s (𝟙 ⦋p⦌) θ u y
  rw [send_id] at h
  exact h

theorem equal_data {c e : Data D n} (a : c.tip = e.tip)
    (h : ∀ (i : V.{u} n) {p} (s : Word J p) (l : V.{u} p) {t} (u : (Right.leg l).obj t)
      (y : (link i).obj t), Right.move rfl (congrArg (fun x => Direct.node x i) a)
      (((getRow c i).run s l).app t (u,y)) = ((getRow e i).run s l).app t (u,y)) : c = e := by
  apply encode.injective
  have aux {x y : (SimplicialNerve C) _⦋n⦌} (v : Grid D x) (w : Grid D y)
      (a : x = y) (h : ∀ (i : V.{u} n) {p} (s : Word J p) (l : V.{u} p) {t} (u : (Right.leg l).obj t)
      (z : (link i).obj t), Right.move rfl (congrArg (fun x => Direct.node x i) a)
        (((v.atVertex i).run s l).app t (u,z)) = ((w.atVertex i).run s l).app t (u,z)) :
      (Sigma.mk x v : Σ x : (SimplicialNerve C) _⦋n⦌, Grid D x) = Sigma.mk y w := by
    subst y
    apply congrArg (Sigma.mk x)
    apply Grid.ext
    funext i
    apply Tracks.ext
    funext p s l
    apply NatTrans.ext
    funext t z
    exact h i s l z.1 z.2
  exact aux _ _ a h

end GLCFoundations.FieldStages.Weights.Discard
