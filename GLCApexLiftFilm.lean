import GLCApexLiftPrism

/-! # Relative square lifting with a simplicial parameter -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
open Cylinder (sides side side_eq Left)
variable {M E Y : SSet.{u}} {p : E ⟶ Y} (hp : Left p)
include hp in
theorem film (b : (M ⊗ I) ⊗ I ⟶ Y) (f : M ⊗ I ⟶ E) (g : Fin 2 → (M ⊗ I ⟶ E))
    (hf : ∀ t x i, p.app t (f.app t (x,i)) = b.app t ((x,i),Span.clock t 0))
    (hg : ∀ j t x i, p.app t ((g j).app t (x,i)) = b.app t ((x,Span.clock t j),i))
    (he : ∀ j t x, (g j).app t (x,Span.clock t 0) = f.app t (x,Span.clock t j)) :
    ∃ H : M ⊗ I ⟶ E, (∀ t x i, p.app t (H.app t (x,i)) = b.app t ((x,i),Span.clock t 1)) ∧
      ∀ j t x, H.app t (x,Span.clock t j) = (g j).app t (x,Span.clock t 1) := by
  let v : ((sides M) : SSet) ⊗ I ⟶ E := {
    app t z := (g (side z.1.property)).app t (z.1.val.1,z.2)
    naturality := by
      intro t s φ
      funext z
      let x := z.1
      have e : side ((sides M).map φ x.property) = side x.property :=
        side_eq _ (congrArg (I.map φ) x.property.choose_spec)
      change (g (side ((sides M).map φ x.property))).app s _ = _
      rw [e]
      exact congrFun ((g (side x.property)).naturality φ) (x.val.1,z.2) }
  have r (t) (x : (sides M).obj t) (i) : p.app t (v.app t (x,i)) = b.app t (x.val,i) :=
    (hg _ _ _ _).trans (congrArg (fun j => b.app t ((x.val.1,j),i)) x.property.choose_spec.symm)
  have q (t) (x : (sides M).obj t) : v.app t (x,Span.clock t 0) = f.app t x.val :=
    (he _ _ _).trans (congrArg (fun j => f.app t (x.val.1,j)) x.property.choose_spec.symm)
  obtain ⟨w,hw,_,ew⟩ := Cylinder.lift hp (sides M) b f v (fun _ _ => hf _ _ _) r q
  refine ⟨endpoint _ 1 ≫ w,fun t x i =>
    congrFun (NatTrans.congr_app hw t) ((x,i),Span.clock t 1),fun j t x => ?_⟩
  let z : (sides M).obj t := ⟨(x,Span.clock t j),j,rfl⟩
  exact (ew t z (Span.clock t 1)).trans (congrArg (fun l => (g l).app t (x,Span.clock t 1))
    (side_eq z.property (j := j) rfl))

end GLCFoundations.FieldStages.Weights.Transport
