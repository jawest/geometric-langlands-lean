import GLCLiftWindowSigned
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}
open MonoidalCategory EndpointPath PathExtension
open Cylinder (Witness)
open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] {A : Ch k}

namespace Signed
open CochainComplex

open Sign

def readSign (f : L ⟶ disk) : ℚ :=
  let c := singleObjXSelf (ComplexShape.up ℤ) (-1) (ModuleCat.of ℚ ℚ)
  (c.inv ≫ f.f (-1) ≫ (mappingCone.snd (𝟙 L)).v (-1) (-1) (add_zero _) ≫ c.hom).hom 1

theorem signs : readSign v = 1 ∧ readSign (-v) = -1 := by
  have e : readSign v = 1 := by
    unfold readSign v
    dsimp only
    rw [← assoc ((mappingCone.inr (𝟙 L)).f _),
      mappingCone.inr_f_snd_v,id_comp,Iso.inv_hom_id]
    rfl
  refine ⟨e,?_⟩
  rw [← e]
  simp [readSign]

def loop (x : Index) (a : Sign) : x ⟶ x := (𝟙 _,a)

theorem invisible (x : Index) (a : Sign) :
    (graded thick).map (loop x a) = 𝟙 _ := by
  ext1 n
  rw [actual]
  change homologyMap (thick.map (loop x a)) n = 𝟙 _
  haveI := (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (quasi x) n)
  apply (cancel_mono (homologyMap (π.app x) n)).mp
  rw [← homologyMap_comp,π.naturality,id_comp]
  change homologyMap (π.app x ≫ D.map (𝟙 _)) n = _
  rw [D.map_id]
  exact congrArg (fun f => homologyMap f n) (comp_id (π.app x))

abbrev point : Index := ({∅},.star)
abbrev insertLine : L ⟶ D.obj point.1 :=
  FieldStages.leg F _ ⟨∅,Finset.mem_singleton_self _⟩

theorem diagonal (u : Ch ℚ) (q : u ⟶ thick.obj point)
    (e : q ≫ thick.map (loop point plus) = q ≫ thick.map (loop point minus)) :
    ¬ QuasiIso q := by
  let p := q ≫ π.app point
  intro h
  haveI := quasi point
  haveI : QuasiIso p := quasiIso_comp q (π.app point)
  let w := fieldQuasiIsoHomotopyEquiv p
  let t := insertLine ≫ w.inv
  have c : t ≫ p ≫ fold point.1 = 𝟙 L := by
    have a : FieldStages.Flat L := fun _ _ => rfl
    have r := FieldStages.rigid a a
      ((w.homotopyInvHomId.compLeft insertLine).compRight (fold point.1))
    have y : insertLine ≫ fold point.1 = 𝟙 L := Sigma.ι_desc _ _
    change (insertLine ≫ w.inv ≫ p) ≫ fold point.1 =
        (insertLine ≫ 𝟙 _) ≫ fold point.1 at r
    rw [comp_id,y] at r
    simpa only [t,assoc] using r
  have s := congrArg (fun f => t ≫ f ≫ (biprod.snd : thick.obj point ⟶ disk)) e
  dsimp only at s
  change t ≫ (q ≫ send (𝟙 point.1) plus) ≫ biprod.snd =
    t ≫ (q ≫ send (𝟙 point.1) minus) ≫ biprod.snd at s
  simp only [assoc,send,biprod.lift_snd] at s
  change t ≫ (q ≫ π.app point) ≫ fold point.1 = 𝟙 L at c
  rw [assoc q,← assoc t,← assoc (t ≫ q)] at c
  simp only [← assoc] at s
  erw [c,id_comp,id_comp] at s
  have bad := congrArg readSign s
  rw [signs.1,signs.2] at bad
  norm_num at bad

theorem obstructed (a : graded thick ⟶ thick) : ¬ QuasiIso (a.app point) := by
  apply diagonal
  rw [← a.naturality,← a.naturality,invisible,invisible]

end Signed

end GLCFoundations.LiftWindow
