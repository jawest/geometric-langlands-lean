import GLCDirectFinalCover
import Mathlib.CategoryTheory.Filtered.Final

/-! Strict restriction of coherent cocones on full final rows. -/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FullFinal
open CoherentNerve Cocones FiniteSubcomplex DirectFinal
open Envelope (index)
open Poset (shape)
open FieldStages.Weights
open scoped FieldStages.Weights

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Ordinary full final functors of posets with filtered source supply
the section extensions. No choice of a retraction on the index enters. -/
theorem ofFinal (f : P →o Q) [IsFiltered P]
    [f.monotone.functor.Full] [f.monotone.functor.Final] :
    FinalSections (index f) := by
  intro E p hp a e
  exact DirectFinal.sections f
    (fun {_ _} l => leOfHom (f.monotone.functor.preimage (homOfLE l)))
    (fun q => ⟨_,leOfHom (Functor.Final.homToLift f.monotone.functor q)⟩) hp a e

/-- Full cocone-space comparison. Its restriction is prescribed exactly.
Only the lift on the second side involves a choice. -/
theorem compare {L K J S : SSet.{u+1}} [SSet.Quasicategory S]
    {i : L ⟶ K} {j : L ⟶ J} {d : K ⟶ S} {e : J ⟶ S}
    (a : FinalSections i) (b : FinalSections j)
    (q : j ≫ e = i ≫ d) :
    ∃ m : under d ⟶ under e,
      m ≫ restrict j q = restrict i rfl ∧ m ≫ target e = target d ∧
      ∀ x : ConeData d 0,
        (IsColimitVertex e (m.app _ x) ↔ IsColimitVertex d x) ∧
        ∀ {T : SSet.{u+1}} [SSet.Quasicategory T] (p : S ⟶ T),
          IsColimitVertex (e ≫ p) (Spaces.applyCone p (m.app _ x)) ↔
          IsColimitVertex (d ≫ p) (Spaces.applyCone p x) := by
  obtain ⟨s,hs⟩ := (coversOfSections b q).section_exists
  let m := restrict (d := d) i rfl ≫ s
  have h : m ≫ restrict j q = restrict i rfl := by
    dsimp only [m]
    rw [Category.assoc,hs,Category.comp_id]
  refine ⟨m,h,?_,fun x => ?_⟩
  · change (m ≫ restrict j q) ≫ target (i ≫ d) = _
    rw [h]
    rfl
  have z := congrFun (NatTrans.congr_app h (op ⦋0⦌)) x
  constructor
  · exact (detectSections b q _).trans
      ((iff_of_eq (congrArg (IsColimitVertex (i ≫ d)) z)).trans
        (detectSections a rfl x).symm)
  intro T _ p
  have t : j ≫ e ≫ p = i ≫ d ≫ p := by rw [← Category.assoc,q,Category.assoc]
  have w : (restrict j t).app _ (Spaces.applyCone p (m.app _ x)) =
      (restrict i rfl).app _ (Spaces.applyCone p x) :=
    congrArg (fun y : ConeData (i ≫ d) 0 => Spaces.applyCone p y) z
  exact (detectSections b t _).trans
    ((iff_of_eq (congrArg (IsColimitVertex (i ≫ d ≫ p)) w)).trans
      (detectSections a rfl (Spaces.applyCone p x)).symm)

/-- Agreement on a common full final row suffices. Only its underlying
poset is required to be filtered. One chosen lift works for every probe. -/
theorem perfect {k R : Type u} [Field k] [PartialOrder R] [IsFiltered P]
    (f : P →o Q) (g : P →o R)
    [f.monotone.functor.Full] [f.monotone.functor.Final]
    [g.monotone.functor.Full] [g.monotone.functor.Final]
    {d : shape Q ⟶ ambient k} {e : shape R ⟶ ambient k}
    (q : index g ≫ e = index f ≫ d)
    {x : ConeData d 0} (hx : IsColimitVertex d x)
    (h : ∀ X : Ch k, PerfectNerve.Good X →
      IsColimitVertex (d ≫ Spaces.toSpaces X) (Spaces.applyCone (Spaces.toSpaces X) x)) :
    ∃ y : ConeData e 0, y.tip = x.tip ∧
      (restrict _ q).app _ y = (restrict (d := d) (index f) rfl).app _ x ∧
      IsColimitVertex e y ∧ ∀ X : Ch k, PerfectNerve.Good X →
        IsColimitVertex (e ≫ Spaces.toSpaces X) (Spaces.applyCone (Spaces.toSpaces X) y) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  obtain ⟨m,z,t,w⟩ := compare (ofFinal f) (ofFinal g) q
  exact ⟨m.app _ x,congrFun (NatTrans.congr_app t _) x,congrFun (NatTrans.congr_app z _) x,
    (w x).1.mpr hx,fun X p => ((w x).2 _).mpr (h X p)⟩

end GLCFoundations.FullFinal
