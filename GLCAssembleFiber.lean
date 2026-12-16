import GLCAssembleTarget

/-! # Extending sections over a constant vertex of a left fibration -/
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

def Over (p : E ⟶ X) (x : X _⦋0⦌) (f : M ⟶ E) :=
  ∀ t z, p.app t (f.app t z) = point x t

def Extends (p : E ⟶ X) (x : X _⦋0⦌) :=
  ∀ {M : SSet.{u}} (A : M.Subcomplex) (a : (A : SSet) ⟶ E), Over p x a →
    ∃ f : M ⟶ E, Over p x f ∧ ∀ t (z : A.obj t), f.app t z.val = a.app t z

def constant (M : SSet.{u}) (x : X _⦋0⦌) : M ⟶ X where
  app t _ := point x t
  naturality i j φ := by
    funext _
    change point x j = X.map φ (X.map _ _)
    rw [← FunctorToTypes.map_comp_apply]; rfl

theorem point_map (p : E ⟶ X) (v : E _⦋0⦌) (t) :
    p.app t (point v t) = point (p.app _ v) t :=
  FunctorToTypes.naturality _ _ p _ _

theorem point_zero (x : X _⦋0⦌) : point x (op ⦋0⦌) = x := by
  change X.map (down 0).op x = _
  rw [show down 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
    op_id,FunctorToTypes.map_id_apply]

theorem Extends.point (e : Extends p x) : ∃ v, p.app _ v = x := by
  let A : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  let a : (A : SSet) ⟶ E := {
    app _ z := False.elim z.property
    naturality := fun _ _ _ => funext (fun z => False.elim z.property) }
  obtain ⟨f,h,_⟩ := e A a (fun _ z => False.elim z.property)
  exact ⟨_,(h (op ⦋0⦌) (ULift.up (𝟙 _))).trans (point_zero _)⟩

/-- A contraction towards a center gives extensions. Reverse the
parameter first, using only non-final horns over the constant base. -/
theorem extends_shrinks (hp : Left p) (h : Shrinks (fiber p x : SSet)) : Extends p x := by
  obtain ⟨c,H,h₀,h₁⟩ := h
  intro M A a ha
  let f := (ChosenFiniteProducts.toUnit M) ≫ c ≫ (fiber p x).ι
  let g : (A : SSet) ⊗ I ⟶ E := {
    app _ z := a.app _ z.1
    naturality := fun _ _ φ => funext (fun z => congrFun (a.naturality φ) z.1) }
  let j (i : Fin 2) := if i = 0 then (Cylinder.inside a ha ▷ I) ≫ H ≫ (fiber p x).ι else g
  have hj (i) (t) (z : A.obj t) (l) :
      p.app t ((j i).app t (z,l)) = (constant (I ⊗ I) x).app t (Span.clock t i,l) := by
    fin_cases i
    · exact (H.app t ((Cylinder.inside a ha).app t z,l)).property
    exact ha _ _
  obtain ⟨G,u,v⟩ := Cylinder.square hp (constant (I ⊗ I) x) g j
    (fun _ _ _ => ha _ _) hj (by
      intro i t z; fin_cases i
      · exact congrArg Subtype.val (h₀ t ((Cylinder.inside a ha).app t z))
      rfl)
  obtain ⟨L,e,_,r⟩ := Cylinder.lift hp A (constant (M ⊗ I) x) f G
    (fun t _ => (c.app t PUnit.unit).property) (fun t z i => u t z i)
    (fun t z => (v 0 t z).trans (congrArg Subtype.val (h₁ t ((Cylinder.inside a ha).app t z))))
  exact ⟨endpoint _ 1 ≫ L,fun t z => congrFun (NatTrans.congr_app e t) (z,Span.clock t 1),
    fun t z => (r t z (Span.clock t 1)).trans (v 1 t z)⟩

end GLCFoundations.CoherentNerve.Cocones.Assembly
