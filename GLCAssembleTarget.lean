import GLCAssembleMixed

/-! # The projection to the tip lifts non-final horns for every indexing shape -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open MonoidalCategory
open Cylinder (Cell)
open Lifting (Horn Kept)
variable {K : SSet.{u}} {d : K ⟶ S} {i : Fin (n+2)}
namespace Target
variable (w : Horn (under d) i) (y : S _⦋n+1⦌)

theorem rim_lift [SSet.Quasicategory S] (hi : i < Fin.last (n+1))
    (h : (w.map (target d)).Matches y) (f : Δ[m] ⟶ K)
    (c : (∂Δ[m] : SSet) ⟶ (choices w y : SSet))
    (e : c ≫ forget w y = (∂Δ[m]).ι ≫ f) :
    ∃ l : Δ[m] ⟶ (choices w y : SSet), (∂Δ[m]).ι ≫ l = c ∧ l ≫ forget w y = f := by
  let z := ofChoice w y c _ e
  let v := w.map (restrict f rfl)
  have q : (v.map (Lifting.rim (f ≫ d))).Matches z := by
    intro j
    have u := choose_face w y c _ e h j
    apply ConeData.ext
    · exact congrArg ConeData.tip u
    exact congrArg ConeData.cells u
  obtain ⟨a,ha,ea⟩ := Lifting.before_last (f ≫ d) hi v z q
  refine ⟨ofCone w y f a (congrArg ConeData.tip ea) ha,?_,rfl⟩
  apply NatTrans.ext
  funext t x
  apply Subtype.ext
  exact Prod.ext (congrFun (NatTrans.congr_app e t) x).symm
    (congrFun (NatTrans.congr_app (congrArg ConeData.cells ea) t) x)

theorem solves [SSet.Quasicategory S] (hi : i < Fin.last (n+1))
    (h : (w.map (target d)).Matches y) : Part.Solves (forget w y) (𝟙 K) := by
  intro u m c
  have old (t) (x : (∂Δ[m] : SSet.{u}).obj t) : c.atMap x.val.down ∈ u.dom.obj t := by
    by_contra bad
    exact x.property ((c.fresh _).mp bad)
  let a : (∂Δ[m] : SSet) ⟶ (choices w y : SSet) := {
    app t x := u.val _ (old t x)
    naturality := by
      intro t s φ
      funext x
      exact (u.val_eq _ _ (c.restrict x.val.down φ).symm).trans (u.nat _ _ _) }
  have e : a ≫ forget w y = (∂Δ[m]).ι ≫ SSet.yonedaEquiv.symm c.x := by
    apply NatTrans.ext
    funext t x
    exact u.lies _ (old t x)
  obtain ⟨l,k,v⟩ := rim_lift w y hi h _ _ e
  refine ⟨SSet.yonedaEquiv l,?_,?_⟩
  · rw [← SSet.yonedaEquiv_comp,v,Equiv.apply_symm_apply]; rfl
  intro t θ ht
  let x : (∂Δ[m] : SSet.{u}).obj t :=
    ⟨ULift.up θ,fun s => (c.fresh θ).mpr s ht⟩
  have j : a.app t x = l.app t x.val := congrFun (NatTrans.congr_app k.symm _) x
  refine j.trans ?_
  exact congrFun (NatTrans.congr_app (SSet.yonedaEquiv.symm_apply_apply l).symm t) x.val

end Target

theorem target_lifts [SSet.Quasicategory S] (d : K ⟶ S) : BeforeLast (target d) := by
  intro n i hi w y h
  obtain ⟨c,e⟩ := Part.section_of_solves (Target.solves w y hi h)
  let a := Target.ofChoice w y c (𝟙 _) e
  refine ⟨⟨y,a.cells,a.base.trans (Category.id_comp _),a.tail⟩,?_,rfl⟩
  intro j
  have q := Target.choose_face w y c (𝟙 _) e h j
  apply ConeData.ext
  · exact h j
  exact (congrArg ConeData.cells q).trans (Category.id_comp _)

theorem under_quasi [SSet.Quasicategory S] (d : K ⟶ S) : SSet.Quasicategory (under d) :=
  Lifting.BeforeLast.source (target_lifts d)

end GLCFoundations.CoherentNerve.Cocones.Assembly
