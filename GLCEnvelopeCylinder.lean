import GLCEnvelopeReverse
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open FieldStages.Weights.Telescope.Ordinal
open SimplicialModule.Boundary
variable {n m : ℕ} {S K L E : SSet.{u}} {d : K ⟶ S}
open CoherentNerve.Span (reverse turn turn_turn turn_comp clock)
open Reflection (turn_face reverse_face)
open EndpointPath (I)

structure Closure (f : L ⟶ K) where
  r : K ⟶ L
  back : f ≫ r = 𝟙 _
  sweep : reverse K ⊗ I ⟶ reverse K
  first : ∀ t z, sweep.app t (z,clock t 0) = f.app t (r.app t z)
  last : ∀ t z, sweep.app t (z,clock t 1) = z
  fixed : ∀ t z i, sweep.app t (f.app t z,i) = f.app t z

theorem sections {f : L ⟶ K} (c : Closure f) {p : E ⟶ K} (h : AfterFirst p)
    (a : L ⟶ E) (e : a ≫ p = f) :
    ∃ b : K ⟶ E, f ≫ b = a ∧ b ≫ p = 𝟙 _ := by
  let A := Subpresheaf.range (Cones.revMap f)
  let m := Cones.revMap (c.r ≫ a)
  have hm (t) (z : K.obj t) : p.app t (m.app t z) = f.app t (c.r.app t z) :=
    congrFun (NatTrans.congr_app e t) _
  obtain ⟨H,u,_,w⟩ := Cylinder.lift (left_of_before (flip h)) A c.sweep m
    (EndpointPath.hold _ ≫ A.ι ≫ m)
    (fun t z => (hm _ _).trans (c.first _ _).symm)
    (by
      rintro t ⟨_,z,rfl⟩ i
      refine (hm t (f.app t z)).trans ?_
      refine Eq.trans ?_ (c.fixed t z i).symm
      exact congrArg (f.app t) (congrFun (NatTrans.congr_app c.back t) z))
    (fun _ _ => rfl)
  let b := (Reflection.unreverse K).inv ≫ Cones.revMap (PathExtension.endpoint _ 1 ≫ H) ≫
    (Reflection.unreverse E).hom
  refine ⟨b,?_,?_⟩
  · apply NatTrans.ext
    funext t z
    exact (w t ⟨_,z,rfl⟩ (clock _ 1)).trans
      (congrArg (a.app t) (congrFun (NatTrans.congr_app c.back t) z))
  apply NatTrans.ext
  funext t z
  exact (congrFun (NatTrans.congr_app u t) (z,clock _ 1)).trans (c.last t z)

end GLCFoundations.FiniteSubcomplex.Envelope
