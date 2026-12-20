import GLCRightExactNerve
import GLCRightExactRaw
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open TruncatedHom ConnectiveFiber ComplexShape SimplicialModule
local notation "M" => FieldStages.Mod k

def viaIso {C E : Type*} [Category C] [Category E] {G G' : C ⥤ E}
    {Z : J ⥤ C} {q : Cocone Z} (h : IsColimit q) (u : G ≅ G')
    (t : IsColimit (G'.mapCocone q)) : IsColimit (G.mapCocone q) := by
  letI : PreservesColimit Z G' := preservesColimit_of_preserves_colimit_cocone h t
  letI : PreservesColimit Z G := preservesColimit_of_natIso Z u.symm
  exact isColimitOfPreserves G h

def zeroIso : tr (R:=k) ⋙ eval M (down ℕ) 0 ≅ cyclesFunctor M (up ℤ) 0 := by
  have hb : embeddingDownNat.BoundaryLE 0 :=
    embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
      (by intro i; change -(i : ℤ) ≠ 1; omega)
  refine NatIso.ofComponents (fun K => K.truncLE'XIsoCycles embeddingDownNat (i' := 0) rfl hb) ?_
  intro K L f
  apply (cancel_mono (L.iCycles 0)).mp
  rw [Category.assoc,Category.assoc]
  change (tr.map f).f 0 ≫ TruncatedHom.read L 0 = _ ≫ cyclesMap f 0 ≫ _
  rw [read_map,cyclesMap_i,← Category.assoc]
  rfl

def succIso (n : ℕ) : tr (R:=k) ⋙ eval M (down ℕ) (n+1) ≅ eval M (up ℤ) (-((n+1 : ℕ) : ℤ)) :=
  NatIso.ofComponents (fun K => atSucc K n) (fun f => read_map f (n+1))

variable [IsFiltered J] {q : Cocone D}

def truncation (h : IsColimit q) : IsColimit (tr.mapCocone q) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  cases n with
  | zero => exact viaIso (G:=tr ⋙ eval M (down ℕ) 0) h zeroIso (cyclesColimit h 0)
  | succ n => exact viaIso (G:=tr ⋙ eval M (down ℕ) (n+1)) h (succIso n) (isColimitOfPreserves (eval M (up ℤ) _) h)

def strictModule (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((maps A).mapCocone q) := by
  letI : (Abelian.DoldKan.Γ (A := M)).IsEquivalence :=
    inferInstanceAs (Abelian.DoldKan.equivalence (A := M)).inverse.IsEquivalence
  let u : maps A ≅ FieldStages.Mapping.maps A :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      rw [Iso.refl_hom,Iso.refl_hom,id_comp,comp_id,FieldStages.Mapping.maps_push]
      rfl)
  exact viaIso h u (isColimitOfPreserves Abelian.DoldKan.Γ (truncation (raw h a)))

def strictSpace (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((underlyingHom A).mapCocone q) := by
  letI : PreservesColimitsOfShape J (forgetToSSet k) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    exact inferInstanceAs (PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ M).obj j ⋙ CategoryTheory.forget M))
  exact isColimitOfPreserves (forgetToSSet k) (strictModule h a)

def strictRight (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((rights A).mapCocone q) := by
  let u : rights A ≅ underlyingHom A ⋙ Right.model :=
    NatIso.ofComponents (fun X => ConeTrack.rightIso k X A) (by
      intro X Y f
      change (_ ≫ _ ≫ (ConeTrack.rightIso k Y A).inv) ≫ (ConeTrack.rightIso k Y A).hom = _
      rw [Category.assoc,Category.assoc,Iso.inv_hom_id,comp_id]
      rfl)
  exact viaIso h u (model_colimit (strictSpace h a))

end GLCFoundations.RightExact
