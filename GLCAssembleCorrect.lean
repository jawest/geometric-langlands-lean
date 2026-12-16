import GLCAssembleFiber

/-! # Correct the projection of a fiber extension relative to the old subcomplex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open MonoidalCategory PathExtension EndpointPath
open Cylinder (Left Shrinks slice fiber point sides side side_eq)
variable {M E : SSet.{u}} {p : E ⟶ X} {k : X ⟶ Y} {x : X _⦋0⦌}

open scoped Classical

def box (A : M.Subcomplex) : (M ⊗ I : SSet).Subcomplex where
  obj t z := z.1 ∈ A.obj t ∨ z.2 = Span.clock t 0 ∨ z.2 = Span.clock t 1
  map φ _ h := h.imp (fun e => A.map φ e)
    (fun r => r.imp (congrArg (I.map φ)) (congrArg (I.map φ)))

theorem vertical (hk : Extends k (k.app _ x)) (A : M.Subcomplex) (f : M ⟶ X)
    (hf : Over k (k.app _ x) f) (e : ∀ t (z : A.obj t), f.app t z.val = point x t) :
    ∃ b : M ⊗ I ⟶ X, (∀ t z, b.app t (z,Span.clock t 0) = f.app t z) ∧
      (∀ t z, b.app t (z,Span.clock t 1) = point x t) ∧
      ∀ t (z : A.obj t) i, b.app t (z.val,i) = point x t := by
  let j (t) (z : (box A).obj t) :=
    if z.val.2 = Span.clock t 0 then f.app t z.val.1 else point x t
  have left (t) (z : (box A).obj t) (h : z.val.2 = Span.clock t 0) :
      j t z = f.app t z.val.1 := if_pos h
  have right (t) (z : (box A).obj t) (h : z.val.1 ∈ A.obj t ∨ z.val.2 = Span.clock t 1) :
      j t z = point x t := by
    unfold j
    split
    next r =>
      rcases h with h|h
      · exact e t ⟨_,h⟩
      have g := congrArg (fun i : I.obj t => i.down.toOrderHom 0) (r.symm.trans h)
      exact ((by decide : (0 : Fin 2) ≠ 1) g).elim
    rfl
  let a : (box A : SSet) ⟶ X := {
    app := j
    naturality := by
      intro t s φ
      funext z
      let w := (box A : SSet).map φ z
      change j s w = X.map φ (j t z)
      by_cases h : z.val.2 = Span.clock t 0
      · rw [left _ _ h,left s w (congrArg (I.map φ) h)]
        exact congrFun (f.naturality φ) z.val.1
      have u : z.val.1 ∈ A.obj t ∨ z.val.2 = Span.clock t 1 :=
        z.property.imp_right (fun q => q.resolve_left h)
      have r : w.val.1 ∈ A.obj s ∨ w.val.2 = Span.clock s 1 :=
        u.imp (fun v => A.map φ v) (congrArg (I.map φ))
      rw [right _ _ u,right _ _ r]
      exact congrFun ((constant (box A : SSet) x).naturality φ) z }
  have ha : Over k (k.app _ x) a := by
    intro t z
    change k.app t (j t z) = _
    unfold j
    split
    · exact hf _ _
    exact point_map _ _ _
  obtain ⟨b,_,g⟩ := hk _ a ha
  exact ⟨b,fun t z => (g t ⟨(z,_),.inr (.inl rfl)⟩).trans (left _ _ rfl),
    fun t z => (g t ⟨(z,_),.inr (.inr rfl)⟩).trans (right _ _ (.inr rfl)),
    fun t z i => (g t ⟨(z.val,i),.inl z.property⟩).trans (right _ _ (.inl z.property))⟩

theorem correct (hp : Left p) (h : Extends (p ≫ k) (k.app _ x)) (hk : Extends k (k.app _ x)) :
    Extends p x := by
  intro M A a ha
  obtain ⟨f,hf,g⟩ := h A a (fun t z =>
    (congrArg (k.app t) (ha t z)).trans (point_map _ _ _))
  obtain ⟨b,l,r,e⟩ := vertical hk A (f ≫ p) hf
    (fun t z => (congrArg (p.app t) (g t z)).trans (ha t z))
  let v : (A : SSet) ⊗ I ⟶ E := {
    app _ z := a.app _ z.1
    naturality := fun _ _ φ => funext (fun z => congrFun (a.naturality φ) z.1) }
  obtain ⟨L,u,_,w⟩ := Cylinder.lift hp A b f v (fun t z => (l t z).symm)
    (fun t z i => (ha t z).trans (e t z i).symm) (fun t z => (g t z).symm)
  exact ⟨endpoint _ 1 ≫ L,fun t z =>
    (congrFun (NatTrans.congr_app u t) (z,Span.clock t 1)).trans (r t z),
    fun t z => w t z (Span.clock t 1)⟩

end GLCFoundations.CoherentNerve.Cocones.Assembly
