import GLCFlagTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Coverage
variable {X P Y : SSet.{u}} {A B D E : X.Subcomplex} {Q : P.Subcomplex}
variable {s t : SimplexCategoryᵒᵖ}

/-- Values on the prescribed part of D × P. -/
structure Wall (A D : X.Subcomplex) (Q : P.Subcomplex) (Y : SSet.{u}) where
  val : ∀ {t} (x : X.obj t), x ∈ D.obj t → ∀ p : P.obj t, x ∈ A.obj t ∨ p ∈ Q.obj t → Y.obj t
  nat : ∀ {t s} (f : t ⟶ s) x h p e,
    val (X.map f x) (D.map f h) (P.map f p) (e.imp (fun a => A.map f a) (fun b => Q.map f b)) =
      Y.map f (val x h p e)

abbrev Total (D : X.Subcomplex) (P Y : SSet.{u}) := (D : SSet) ⊗ P ⟶ Y

def Fits (w : Wall A D Q Y) (v : Total D P Y) :=
  ∀ {t} (x : X.obj t) (h : x ∈ D.obj t) (p : P.obj t) (e : x ∈ A.obj t ∨ p ∈ Q.obj t),
    v.app t (⟨x,h⟩,p) = w.val x h p e

def Extends (A D : X.Subcomplex) :=
  ∀ {P Y : SSet.{u}} [SSet.KanComplex Y] {Q : P.Subcomplex} (w : Wall A D Q Y),
    ∃ v : Total D P Y, Fits w v

def Wall.down (w : Wall A D Q Y) (l : E ≤ D) : Wall A E Q Y where
  val x h p e := w.val x (l _ h) p e
  nat f x h p e := w.nat f x (l _ h) p e

def frame (A D : X.Subcomplex) (Q : P.Subcomplex) : ((D : SSet) ⊗ P : SSet).Subcomplex where
  obj t z := z.1.val ∈ A.obj t ∨ z.2 ∈ Q.obj t
  map f _ e := e.imp (fun a => A.map f a) (fun b => Q.map f b)

def Wall.hom (w : Wall A D Q Y) : (frame A D Q : SSet) ⟶ Y where
  app _ z := w.val z.val.1.val z.val.1.property z.val.2 z.property
  naturality _ _ f := funext fun z => w.nat f _ _ _ z.property

def Agree (v : Total D P Y) (g : Total E P Y) :=
  ∀ {t} (x : X.obj t) (h : x ∈ D.obj t) (k : x ∈ E.obj t) (p : P.obj t),
    v.app t (⟨x,h⟩,p) = g.app t (⟨x,k⟩,p)

def down (v : Total D P Y) (l : E ≤ D) : Total E P Y where
  app t z := v.app t (⟨z.1.val,l _ z.1.property⟩,z.2)
  naturality _ _ f := funext fun z => congrFun (v.naturality f) (⟨z.1.val,l _ z.1.property⟩,z.2)

end Coverage
end GLCFoundations.Spaces.Subsets
