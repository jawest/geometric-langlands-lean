import GLCSpanExContraction

/-! # Singleton tests recover the original projected vertices exactly -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}


def singleton : Grid.{u,v} 0 _⦋0⦌ :=
  ULift.up ⟨OrderHom.const _ Set.univ,fun _ => ⟨first 0,Set.mem_univ _⟩⟩

theorem evaluate_zero (z : (Right.hom P T) _⦋0⦌) :
    (((evaluate P T).app (op ⦋0⦌) z).app (op ⦋0⦌) singleton) = z := by
  apply ((flagsIso P T).app (op ⦋0⦌)).toEquiv.injective
  apply ULift.ext
  change Right.read (n := 0) (((evaluate P T).app (op ⦋0⦌) z).app (op ⦋0⦌) singleton) = Right.read z
  rw [evaluate_read]
  apply Family.ext
  funext i
  obtain rfl : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  apply NatTrans.ext
  funext t p
  let a := singleton.{u,v}
  change (sHom P T).map (cut p).op
    (((Right.read z).maps (anchor a)).app (op ⦋0⦌) (suffix (through a))) = _
  have h (j : V.{u} 0) (b : (leg j) _⦋0⦌) :
      (sHom P T).map (cut p).op (((Right.read z).maps j).app (op ⦋0⦌) b) =
        ((Right.read z).maps (first 0)).app t p := by
    obtain rfl : j = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    refine (congrFun (((Right.read z).maps (first 0)).naturality (cut p).op) b).symm.trans ?_
    exact congrArg (((Right.read z).maps (first 0)).app t)
      ((unique_path ((leg (first 0)).map (cut p).op b)).trans (unique_path p).symm)
  exact h _ _

end GLCFoundations.CoherentNerve.Span.Under

open CategoryTheory.Limits HomologicalComplex CochainComplex
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (fixedOpp k T f 0) _⦋0⦌) {n m : ℕ}


def coneVertex (x : (coneMorphisms k T f d) _⦋0⦌) : (squareFiber k T f d) _⦋0⦌ :=
  ((coneComparison k T f d).app (op ⦋0⦌) x).app (op ⦋0⦌) Under.singleton

theorem coneVertex_base (x : (coneMorphisms k T f d) _⦋0⦌) :
    (baseMap (squareMap k T f) d).app _ (coneVertex k T f d x) =
      (coneProjection k T f d).app _ x := by
  letI := mappingSimplicialCategory (A := A) k
  exact (congrFun (NatTrans.congr_app (coneTest_base k T f d x) (op ⦋0⦌))
    Under.singleton).trans (evaluate_zero (Under.arrow x))

end GLCFoundations.ConeTrack
