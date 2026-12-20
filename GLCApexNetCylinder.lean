import GLCApexNetPlan
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

open MonoidalCategory EndpointPath PathExtension
open CoherentNerve.Span (clock)
open Cylinder (sides side side_eq)

variable {d : K ⟶ S} {x : Local d} {p : P ⟶ Index K}

namespace Plan

def cylinder (p : P ⟶ Index K) : P ⊗ I ⟶ Index K where
  app t z := p.app t z.1
  naturality _ _ θ := funext fun z => congrFun (p.naturality θ) z.1

def ends (a : Fin 2 → Plan x p) : Plan x ((sides P).ι ≫ cylinder p) where
  val z := (a (side z.property)).val z.val.1
  lower z := (a (side z.property)).lower z.val.1
  nat θ z i l := by
    have e : side ((sides P).map θ z.property) = side z.property :=
      side_eq _ (congrArg (I.map θ) z.property.choose_spec)
    change (a (side ((sides P).map θ z.property))).val _ _ _ = _
    rw [e]
    exact (a (side z.property)).nat θ z.val.1 i l
  base z := (a (side z.property)).base z.val.1

/-- Any two complete choices with fixed local vertices are joined
through complete choices. This includes all the cone legs, and p
may itself have extra simplicial parameters. -/
theorem between (a : Fin 2 → Plan x p) :
    ∃ b : Plan x (cylinder p),
      (∀ j t (z : P.obj t) i l, b.val (z,clock t j) i l = (a j).val z i l) ∧
      ∀ j, endpoint P j ≫ b.apex = (a j).apex := by
  obtain ⟨b,e⟩ := relative (sides P) (ends a)
  have q (j : Fin 2) (t) (z : P.obj t) i (l : i ≤ first p z) :
      b.val (z,clock t j) i l = (a j).val z i l := by
    let y : (sides P).obj t := ⟨(z,clock t j),j,rfl⟩
    exact (e t y i l).trans (congrArg (fun r => (a r).val z i l)
      (side_eq y.property (j:=j) rfl))
  refine ⟨b,q,?_⟩
  intro j
  apply NatTrans.ext
  funext t z
  exact congrArg ConeData.tip (q j t z _ le_rfl)

end Plan

end GLCFoundations.ApexNet
