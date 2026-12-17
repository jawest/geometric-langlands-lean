import GLCSweepPaint
/-! # A simplex with nonzero top cochain in every homogeneous coordinate -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

namespace Detector
open CochainComplex.HomComplex HomologicalComplex AlexanderWhitney TruncatedHom
open FieldStages.Rational (U)
open Outgoing (cell)

def cochain (j : vectors U) : Cochain (Outgoing.cell U j) U (-2) :=
  Cochain.mk fun i _ _ =>
    if h : i = j.1 then (singleObjXIsoOfEq _ j.1 (ModuleCat.of ℚ ℚ) i h).hom else 0

theorem nonzero (j : vectors U) : cochain j ≠ 0 := by
  intro h
  have r := Cochain.congr_v h j.1 (j.1 + -2) rfl
  simp only [cochain,Cochain.mk_v,dite_true,Cochain.zero_v] at r
  let a := singleObjXIsoOfEq (ComplexShape.up ℤ) j.1 (ModuleCat.of ℚ ℚ) j.1 rfl
  have v : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
    rw [← a.inv_hom_id,show a.hom = 0 from r,comp_zero]
  exact one_ne_zero (α := ℚ) (congrArg (fun f => ModuleCat.Hom.hom f (1 : ℚ)) v)

abbrev iso (j : vectors U) := (HomologicalComplex.eval _ _ 2).mapIso (mappingChainIso ℚ (Outgoing.cell U j) U)

def full (j : vectors U) : (piece U U j) _⦋2⦌ :=
  (includeN (piece U U j) 2).hom ((iso j).inv.hom
    ((atSucc (linearHomComplex ℚ (Outgoing.cell U j) U) 1).inv.hom (cochain j)))

theorem full_read (j : vectors U) :
    (simplexRead ℚ (Outgoing.cell U j) U 2).hom (full j) = cochain j := by
  let f := atSucc (linearHomComplex ℚ (Outgoing.cell U j) U) 1
  have e : includeN (piece U U j) 2 ≫ simplexRead ℚ (Outgoing.cell U j) U 2 =
      (iso j).hom ≫ f.hom := by
    rw [simplexRead,← Category.assoc,includeN_project,Category.id_comp]
    rfl
  rw [full,← LinearMap.comp_apply,← ModuleCat.hom_comp,e]
  change ((iso j).hom ≫ f.hom).hom ((iso j).inv.hom (f.inv.hom (cochain j))) = _
  rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,Iso.inv_hom_id_assoc]
  exact congrArg (fun m => ModuleCat.Hom.hom m (cochain j)) f.inv_hom_id

abbrev whole : (Vals U U) _⦋2⦌ := BK.assemble U U (n := op ⦋2⦌) full

def triangle : (Vals U U) _⦋2⦌ :=
  whole - ((Vals U U).σ 0).hom (((Vals U U).δ 0).hom whole)

theorem triangle_face : ((Vals U U).δ 0).hom triangle = 0 := by
  rw [triangle,map_sub,sub_eq_zero]
  exact (congrArg (fun f => ModuleCat.Hom.hom f (((Vals U U).δ 0).hom whole))
    ((Vals U U).δ_comp_σ_self (i := (0 : Fin 2)))).symm

theorem triangle_read (j : vectors U) :
    (simplexRead ℚ (Outgoing.cell U j) U 2).hom ((BK.proj U U j).app (op ⦋2⦌) triangle) =
      cochain j := by
  let f := MappingFiber.restrict ℚ U (Outgoing.attach U j)
  have e : (f.app (op ⦋2⦌)).hom whole = full j := BK.assemble_proj U U (n := op ⦋2⦌) full j
  change (simplexRead ℚ (Outgoing.cell U j) U 2).hom ((f.app _).hom triangle) = _
  have g := FunctorToTypes.naturality _ _ (underlyingMap f)
    (SimplexCategory.σ (0 : Fin 2)).op (((Vals U U).δ 0).hom whole)
  have r : (f.app (op ⦋2⦌)).hom (((Vals U U).σ 0).hom (((Vals U U).δ 0).hom whole)) =
      ((piece U U j).σ 0).hom ((f.app (op ⦋1⦌)).hom (((Vals U U).δ 0).hom whole)) := g
  rw [triangle,map_sub,e,map_sub,full_read,r]
  exact sub_eq_self.mpr (simplexRead_degenerate ℚ (Outgoing.cell U j) U (0 : Fin 2) _)

end Detector
end GLCFoundations.FieldStages.Weights.Sweep
