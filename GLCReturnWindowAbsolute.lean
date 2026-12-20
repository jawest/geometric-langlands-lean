import GLCReturnWindowNet
import GLCCutCoreAbsolute
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.ReturnWindow
open scoped Classical
open Ladder (ArrowCode tag)
open Ladder.Window (nodes src dst)
open CoherentNerve CoherentNerve.Cocones FilteredField
open CommaFinal (act)
open Cylinder (Witness)
variable {J : Type u} [SmallCategory J] {o : J} {S T : SSet.{u+1}}

theorem onArrow {B : Type u} [SmallCategory B] (F : J ⥤ B) {i j : J} (f : i ⟶ j) :
    (act F).app _ (interval f) = interval (F.map f) := by
  apply ULift.ext
  refine ComposableArrows.ext₁ rfl rfl ?_
  change F.map f = 𝟙 _ ≫ F.map f ≫ 𝟙 _
  rw [id_comp,comp_id]

abbrev Returns (d : shape J ⟶ S) (o : J) :=
  Extendible (o:=o) (fun _ f => Witness S (d.app _ (interval f)))

variable [IsFiltered J] {d : shape J ⟶ S} [SSet.Quasicategory S]

theorem reversible (h : Returns d o) : ApexCut.Reversible (act (net h) ≫ d) := by
  intro s
  rw [ApexCut.spoke_eq,NatTrans.comp_app]
  change Witness S (d.app _ ((act (net h)).app _ _))
  rw [onArrow]
  let p := leg h (∅ : Batch J)
  let q := (net h).map (ApexCut.start s)
  let z : (shape J) _⦋2⦌ := ULift.up (ComposableArrows.mk₂ p q)
  have u (i : Fin 3) : S.δ i (d.app _ z) =
      d.app _ (ULift.up ((nerve J).δ i (ComposableArrows.mk₂ p q))) :=
    (congrFun (d.naturality (SimplexCategory.δ i).op) z).symm
  have v := (ChartColimit.pre (d.app _ z) (by
    rw [u,nerve.δ₂_mk₂_eq]
    exact (build h ∅).marked)).mpr (by
      rw [u,nerve.δ₁_mk₂_eq]
      change Witness S (d.app _ (interval (leg h ∅ ≫
        (net h).map (homOfLE (show (∅ : Batch J) ≤ s from Finset.empty_subset _)))))
      rw [agree]
      exact (build h s).marked)
  rw [u,nerve.δ₀_mk₂_eq] at v
  exact v

theorem absolute (h : Returns d o) {x : ConeData d 0} (hx : IsColimitVertex d x)
    [SSet.Quasicategory T] (p : S ⟶ T) : IsColimitVertex _ (Spaces.applyCone p x) := by
  let y := (Cocones.restrict (d:=d) (act (net h)) rfl).app _ x
  have hy := (CommaFinal.detect (net h) d x).mp hx
  have r := reversible h
  exact (CommaFinal.detect (net h) (d ≫ p) (Spaces.applyCone p x)).mpr
    (ApexCut.absolute y (ApexCut.legs y r (CutCore.root_leg r hy)) p)

theorem chosen (h : Returns d o) :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧
      ∀ {T : SSet.{u+1}} [SSet.Quasicategory T] (p : S ⟶ T),
        IsColimitVertex _ (Spaces.applyCone p x) := by
  obtain ⟨z,b,_⟩ := CutCore.universal (reversible h)
  obtain ⟨x,a,_⟩ := CommaFinal.realize (net h) d z b
  exact ⟨x,a,fun {_} _ p => absolute h a p⟩

end GLCFoundations.ReturnWindow
