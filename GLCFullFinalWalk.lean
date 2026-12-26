import GLCFullFinal
import GLCWalkGraph

/-! Coherent transport across a walking isomorphism on a common full final row. -/
open CategoryTheory Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FullFinal
open CoherentNerve Cocones FiniteSubcomplex DirectFinal WalkChange
open Envelope (index)
open Poset (shape)
open FieldStages.Weights
open scoped FieldStages.Weights

variable {L K J S : SSet.{u+1}}

theorem graphSections (a : L ⟶ Walk) : FinalSections (graph a) :=
  fun {_ _} h x e => Envelope.sections (close a) h x e

/-- Use the whole walking isomorphism on the row, including alternating
strings. The comparison lifts to a cocone on the cylinder with both
prescribed restrictions. The two choices work simultaneously for every
postcomposition, without requiring sections natural in that functor. -/
theorem viaWalk [SSet.Quasicategory S]
    {i : L ⟶ K} {j : L ⟶ J} {d : K ⟶ S} {e : J ⟶ S}
    (fi : FinalSections i) (fj : FinalSections j)
    {a b : L ⟶ Walk} {M : L ⊗ Walk ⟶ S}
    (u : graph a ≫ M = i ≫ d) (v : graph b ≫ M = j ≫ e) :
    ∃ (w : under d ⟶ under M) (m : under d ⟶ under e),
      w ≫ restrict _ u = restrict i rfl ∧
      w ≫ restrict _ v = m ≫ restrict j rfl ∧
      w ≫ target M = target d ∧ m ≫ target e = target d ∧
      ∀ x : ConeData d 0,
        (IsColimitVertex e (m.app _ x) ↔ IsColimitVertex d x) ∧
        ∀ {T : SSet.{u+1}} [SSet.Quasicategory T] (p : S ⟶ T),
          IsColimitVertex (e ≫ p) (Spaces.applyCone p (m.app _ x)) ↔
          IsColimitVertex (d ≫ p) (Spaces.applyCone p x) := by
  obtain ⟨w,hw,tw,pw⟩ := compare (d := d) fi (graphSections a) u
  obtain ⟨n,hn,tn,pn⟩ := compare (d := M) (graphSections b) fj v.symm
  refine ⟨w,w ≫ n,hw,?_,tw,by rw [Category.assoc,tn,tw],fun x => ?_⟩
  · have z : n ≫ restrict j (rfl : j ≫ e = j ≫ e) = restrict _ v := by
      apply NatTrans.ext
      funext t x
      have q := congrFun (NatTrans.congr_app hn t) x
      have a := congrArg (fun y : ConeData (graph b ≫ M) t.unop.len => y.tip) q
      have b' := congrArg (fun y : ConeData (graph b ≫ M) t.unop.len => y.cells) q
      exact ConeData.ext a b'
    rw [Category.assoc,z]
  · exact ⟨((pn (w.app _ x)).1).trans (pw x).1,
      fun p => ((pn (w.app _ x)).2 p).trans ((pw x).2 p)⟩

/-- Ordinary full final order maps from one filtered poset suffice.
The apex and the two restricted cocones are witnessed by the same lift. -/
theorem perfectWalk {P Q R k : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    [Field k] [IsFiltered P] (f : P →o Q) (g : P →o R)
    [f.monotone.functor.Full] [f.monotone.functor.Final]
    [g.monotone.functor.Full] [g.monotone.functor.Final]
    {d : shape Q ⟶ ambient k} {e : shape R ⟶ ambient k}
    {a b : shape P ⟶ Walk} {M : shape P ⊗ Walk ⟶ ambient k}
    (u : graph a ≫ M = index f ≫ d) (v : graph b ≫ M = index g ≫ e)
    {x : ConeData d 0} (hx : IsColimitVertex d x)
    (h : ∀ X : Ch k, PerfectNerve.Good X →
      IsColimitVertex (d ≫ Spaces.toSpaces X) (Spaces.applyCone (Spaces.toSpaces X) x)) :
    ∃ (z : ConeData M 0) (y : ConeData e 0),
      z.tip = x.tip ∧ y.tip = x.tip ∧
      (restrict _ u).app _ z = (restrict (index f) rfl).app _ x ∧
      (restrict _ v).app _ z = (restrict (index g) rfl).app _ y ∧
      IsColimitVertex e y ∧ ∀ X : Ch k, PerfectNerve.Good X →
        IsColimitVertex (e ≫ Spaces.toSpaces X) (Spaces.applyCone (Spaces.toSpaces X) y) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  obtain ⟨w,m,l,r,t,s,p⟩ := viaWalk (d := d) (e := e) (ofFinal f) (ofFinal g) u v
  exact ⟨w.app _ x,m.app _ x,congrFun (NatTrans.congr_app t _) x,
    congrFun (NatTrans.congr_app s _) x,congrFun (NatTrans.congr_app l _) x,
    congrFun (NatTrans.congr_app r _) x,(p x).1.mpr hx,fun X a => ((p x).2 _).mpr (h X a)⟩

end GLCFoundations.FullFinal
