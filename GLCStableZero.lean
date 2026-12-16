import GLCSquareTotalApex

/-! # The zero complex as an initial and terminal coherent vertex

In both directions the actual mapping spaces are strictly terminal simplicial
sets. Reversal of the nerve supplies the incoming version of this assertion.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open scoped ZeroObject
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.StableSquare
open CoherentNerve CoherentNerve.Right CoherentNerve.Span.Under CoherentNerve.Reflection
open SimplicialModule
open ConeTrack (rightMaps rightIso rightRestrict)

theorem contraction {K : SSet.{u}} (h : IsTerminal K) : contracts K :=
  ⟨h.from _,h.from _,h.hom_ext _ _,h.hom_ext _ _⟩

def terminalModel {K : SSet.{u}} (v₀ : ∀ t, K.obj t)
    (h : ∀ t (x y : K.obj t), x = y) : IsTerminal (model.{u,v}.obj K) := by
  have e (t : SimplexCategoryᵒᵖ) (x y : (model.{u,v}.obj K).obj t) : x = y := by
    apply ULift.ext
    apply Family.ext
    funext i
    apply NatTrans.ext
    funext s a
    apply h
  exact IsTerminal.ofUniqueHom
    (fun X => { app := fun t _ => ULift.up ((embed K).app t (v₀ t))
                naturality := by intro s t θ; funext a; apply e })
    (by intro X f; apply NatTrans.ext; funext t a; apply e)

variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ)
  {Z : CochainComplex A ℤ}

abbrev vertex (Z : CochainComplex A ℤ) : (mappingNerve (A := A) k) _⦋0⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  Right.point Z

def incomingIso (Z : CochainComplex A ℤ) :
    incoming (S := mappingNerve k) (vertex k T) (vertex k Z) ≅
      model.{u,max u v}.obj (underlying (mappingModule k T Z)) :=
  letI := mappingSimplicialCategory (A := A) k
  mapsIso (nerveIso (CochainComplex A ℤ)) (opposite_point Z) (opposite_point T) ≪≫
    flagsIso (op Z) (op T)

theorem from_zero (h : IsZero Z) (t : SimplexCategoryᵒᵖ) (x : (mappingModule k Z T).obj t) :
    x = 0 := by
  have e := SignedSpan.res_id k T t x
  rw [h.eq_of_src (𝟙 Z) 0,SignedSpan.res_zero] at e
  exact e.symm

theorem to_zero (h : IsZero Z) (t : SimplexCategoryᵒᵖ) (x : (mappingModule k T Z).obj t) :
    x = 0 := by
  have e := SignedCospan.res_id k T t x
  rw [h.eq_of_src (𝟙 Z) 0,SignedCospan.res_zero] at e
  exact e.symm

def outTerminal (h : IsZero Z) : IsTerminal (rightMaps k T Z) :=
  IsTerminal.ofIso (terminalModel (K := underlying (mappingModule k Z T)) (fun _ => 0)
    (fun t x y => (from_zero k T h t x).trans (from_zero k T h t y).symm)) (rightIso k T Z).symm

def inTerminal (h : IsZero Z) :
    IsTerminal (incoming (S := mappingNerve k) (vertex k T) (vertex k Z)) :=
  IsTerminal.ofIso (terminalModel (K := underlying (mappingModule k T Z)) (fun _ => 0)
    (fun t x y => (to_zero k T h t x).trans (to_zero k T h t y).symm)) (incomingIso k T Z).symm

theorem zero_initial (h : IsZero Z) : RightInitial (vertex k Z) := by
  refine ⟨mappingNerve_quasicategory k,?_⟩
  intro y
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨Y,rfl⟩ := (simplicialNerveVertices (C := CochainComplex A ℤ)).symm.surjective y
  exact contraction (outTerminal k Y h)

theorem zero_final (h : IsZero Z) : Square.IsFinalVertex (vertex k Z) := by
  letI : SSet.Quasicategory (mappingNerve (A := A) k) := mappingNerve_quasicategory k
  apply FiberCone.Cospan.Terminal.initial_of_incoming
  intro y
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨Y,rfl⟩ := (simplicialNerveVertices (C := CochainComplex A ℤ)).symm.surjective y
  exact contraction (inTerminal k Y h)

theorem zero_vertex [HasZeroObject (CochainComplex A ℤ)] :
    RightInitial (vertex k (0 : CochainComplex A ℤ)) ∧
    Square.IsFinalVertex (vertex k (0 : CochainComplex A ℤ)) :=
  ⟨zero_initial k (isZero_zero _),zero_final k (isZero_zero _)⟩

end GLCFoundations.StableSquare
