import GLCCylinderOuter

/-! # Lifting inversion and terminality

Two lifts suffice. The first supplies a left inverse and the second
a left inverse to that inverse. Their triangle relations imply
invertibility in the actual homotopy category. The second triangle
also transports the incoming mapping-space contractions.
-/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
open scoped ReflQuiver

/-- Two inverse triangles downstairs, sharing their other short edge. -/
def Witness (X : SSet.{u}) (e : X _⦋1⦌) : Prop :=
  ∃ a b : X _⦋2⦌, X.δ 2 a = e ∧ X.δ 0 b = e ∧ X.δ 0 a = X.δ 2 b ∧
    X.δ 1 a = X.σ 0 (X.δ 1 e) ∧ X.δ 1 b = X.σ 0 (X.δ 0 e)

abbrev corner (X : SSet.{u}) (x : X _⦋0⦌) : Ho.V X := x
def arrow (X : SSet.{u}) (e : X _⦋1⦌) :
    corner X (X.δ 1 e) ⟶ corner X (X.δ 0 e) := ⟨e,rfl,rfl⟩
abbrev classOf (X : SSet.{u}) (e : X _⦋1⦌) := Ho.gen (arrow X e)

structure Lifted (X : SSet.{u}) (e : X _⦋1⦌) where
  a : X _⦋2⦌
  b : X _⦋2⦌
  second : X.δ 0 b = e
  common : X.δ 0 a = X.δ 2 b
  diagA : X.δ 1 a = X.σ 0 (X.δ 1 e)
  diagB : X.δ 1 b = X.σ 0 (X.δ 0 e)

variable {e : E _⦋1⦌}

theorem RightTwo.lifted {p : E ⟶ X} (hp : RightTwo p)
    (h : Witness X (p.app _ e)) : Nonempty (Lifted E e) := by
  obtain ⟨a,b,_,be,ab,da,db⟩ := h
  have n (i : Fin 2) : p.app _ (E.σ 0 (E.δ i e)) = X.σ 0 (X.δ i (p.app _ e)) :=
    (congrFun (p.naturality (SimplexCategory.σ 0).op) _).trans
      (congrArg (X.σ 0) (congrFun (p.naturality (SimplexCategory.δ i).op) e))
  obtain ⟨v,hv,dv,ev⟩ := hp e (E.σ 0 (E.δ 0 e)) b
    (congrFun (E.δ_comp_σ_self (i := (0 : Fin 1))) _).symm be (db.trans (n 0).symm)
  have r : E.δ 0 (E.δ 2 v) = E.δ 0 (E.σ 0 (E.δ 1 e)) := by
    rw [show E.δ 0 (E.δ 2 v) = E.δ 1 (E.δ 0 v) from
      congrFun (E.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) v,hv]
    exact (congrFun (E.δ_comp_σ_self (i := (0 : Fin 1))) _).symm
  have s : X.δ 0 a = p.app _ (E.δ 2 v) := by
    rw [ab,← ev]
    exact (congrFun (p.naturality (SimplexCategory.δ 2).op) v).symm
  obtain ⟨u,hu,du,_⟩ := hp (E.δ 2 v) (E.σ 0 (E.δ 1 e)) a r s (da.trans (n 1).symm)
  exact ⟨u,v,hv,hu,du,dv⟩

namespace Lifted
variable (w : Lifted E e)

theorem middle_source : E.δ 1 (E.δ 0 w.a) = E.δ 0 e := by
  rw [w.common,show E.δ 1 (E.δ 2 w.b) = E.δ 1 (E.δ 1 w.b) from
    congrFun (E.δ_comp_δ (i := (1 : Fin 2)) le_rfl) _,w.diagB]
  exact congrFun (E.δ_comp_σ_succ (i := (0 : Fin 1))) _

theorem middle_target : E.δ 0 (E.δ 0 w.a) = E.δ 1 e := by
  rw [← show E.δ 0 (E.δ 1 w.a) = E.δ 0 (E.δ 0 w.a) from
    congrFun (E.δ_comp_δ (i := (0 : Fin 2)) le_rfl) _,w.diagA]
  exact congrFun (E.δ_comp_σ_self (i := (0 : Fin 1))) _

theorem first_source : E.δ 1 (E.δ 2 w.a) = E.δ 1 e := by
  rw [show E.δ 1 (E.δ 2 w.a) = E.δ 1 (E.δ 1 w.a) from
    congrFun (E.δ_comp_δ (i := (1 : Fin 2)) le_rfl) _,w.diagA]
  exact congrFun (E.δ_comp_σ_succ (i := (0 : Fin 1))) _

theorem first_target : E.δ 0 (E.δ 2 w.a) = E.δ 0 e :=
  (congrFun (E.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) w.a).trans w.middle_source

include w in
theorem isIso : IsIso (classOf E e) := by
  let x : Ho.V E := E.δ 1 e
  let y : Ho.V E := E.δ 0 e
  let f := arrow E e
  let r : y ⟶ x := ⟨E.δ 0 w.a,w.middle_source,w.middle_target⟩
  let g : x ⟶ y := ⟨E.δ 2 w.a,w.first_source,w.first_target⟩
  have h : Ho.gen r ≫ Ho.gen f = 𝟙 _ :=
    (Ho.triangle w.b r f (𝟙rq y) w.common.symm w.second w.diagB).symm.trans (Ho.gen_id y)
  have l : Ho.gen g ≫ Ho.gen r = 𝟙 _ :=
    (Ho.triangle w.a g r (𝟙rq x) rfl rfl w.diagA).symm.trans (Ho.gen_id x)
  have eq : Ho.gen g = Ho.gen f := by
    rw [← Category.comp_id (Ho.gen g),← h,← Category.assoc,l,Category.id_comp]
  rw [eq] at l
  exact ⟨Ho.gen r,l,h⟩

include w in
theorem terminal [SSet.Quasicategory E] (h : RightInitial (X := reverse E) (E.δ 0 e)) :
    RightInitial (X := reverse E) (E.δ 1 e) :=
  terminal_retract (X := E) _ _ w.a w.diagA w.first_source w.middle_source w.middle_target h

end Lifted

theorem reflect_equivalence {p : E ⟶ X} (hp : RightTwo p) (h : Witness X (p.app _ e)) :
    IsIso (classOf E e) := (hp.lifted (e := e) h).some.isIso

end GLCFoundations.Cylinder
