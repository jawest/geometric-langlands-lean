import GLCAssembleRight

/-! # Extending a comparison over one missing simplex of a simplicial set -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open scoped Classical
open Cylinder (Cell)
variable {M E : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {p : E ⟶ X} {b : M ⟶ X}

structure Part (p : E ⟶ X) (b : M ⟶ X) where
  dom : M.Subcomplex
  val : ∀ {t} (x : M.obj t), x ∈ dom.obj t → E.obj t
  nat : ∀ {t s} (φ : t ⟶ s) x (h : x ∈ dom.obj t),
    val (M.map φ x) (dom.map φ h) = E.map φ (val x h)
  lies : ∀ {t} x (h : x ∈ dom.obj t), p.app t (val x h) = b.app t x

namespace Part
instance partPreorder : Preorder (Part p b) where
  le a d := ∃ h : a.dom ≤ d.dom, ∀ t x (j : x ∈ a.dom.obj t), d.val x (h t j) = a.val x j
  le_refl _ := ⟨le_rfl,fun _ _ _ => rfl⟩
  le_trans _ _ _ := by
    rintro ⟨h,u⟩ ⟨e,v⟩
    exact ⟨h.trans e,fun t x j => (v _ _ _).trans (u _ _ j)⟩

variable (u : Part p b)

theorem val_eq {x y : M.obj t} (h : x ∈ u.dom.obj t) (k : y ∈ u.dom.obj t) (e : x = y) :
    u.val x h = u.val y k := by subst y; rfl

def wall (c : Cell u.dom (n+1)) : Shell E n where
  face j := u.val (M.δ j c.x) (c.small (Nat.lt_succ_self _) _)
  compat := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j h
      change E.map _ _ = E.map _ _
      rw [← u.nat,← u.nat]
      exact u.val_eq _ _ (SSet.δ_comp_δ_apply h c.x)

theorem solve (hp : Covers p) (c : Cell u.dom n) :
    ∃ z : E _⦋n⦌, p.app _ z = b.app _ c.x ∧ ∀ {t} (θ : t.unop ⟶ ⦋n⦌)
      (h : c.atMap θ ∈ u.dom.obj t), u.val _ h = E.map θ.op z := by
  cases n with
  | zero =>
    obtain ⟨z,e⟩ := hp.point (b.app _ c.x)
    exact ⟨z,e,fun θ h => ((c.fresh θ).mpr
      (fun _ => ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩) h).elim⟩
  | succ n =>
    have e : ((u.wall c).map p).Matches (b.app _ c.x) :=
      fun j => (FunctorToTypes.naturality _ _ b (SimplexCategory.δ j).op _).symm.trans
        (u.lies _ _).symm
    obtain ⟨z,hz,pz⟩ := hp.lift _ _ e
    refine ⟨z,pz,?_⟩
    intro t θ h
    have g : ¬ Function.Surjective θ.toOrderHom := fun r => (c.fresh θ).mpr r h
    obtain ⟨j,hj⟩ := not_forall.mp g
    let f := SimplexCategory.factor_δ (Right.arr θ) j
    have k : f ≫ SimplexCategory.δ j = θ :=
      SimplexCategory.factor_δ_spec (Right.arr θ) j (fun i r => hj ⟨i,r⟩)
    have a := u.nat f.op (M.δ j c.x) (c.small (Nat.lt_succ_self _) _)
    refine (u.val_eq _ _ ?_).trans (a.trans ((congrArg (E.map f.op) (hz j).symm).trans ?_))
    · change M.map θ.op c.x = M.map f.op (M.map _ c.x)
      rw [← FunctorToTypes.map_comp_apply,← op_comp,k]
    change E.map f.op (E.map _ z) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,k]

def Solves (p : E ⟶ X) (b : M ⟶ X) :=
  ∀ (u : Part p b) {n} (c : Cell u.dom n),
    ∃ z : E _⦋n⦌, p.app _ z = b.app _ c.x ∧ ∀ {t} (θ : t.unop ⟶ ⦋n⦌)
      (h : c.atMap θ ∈ u.dom.obj t), u.val _ h = E.map θ.op z

theorem add (hp : Solves p b) (c : Cell u.dom n) :
    ∃ v : Part p b, u ≤ v ∧ c.x ∈ v.dom.obj _ := by
  obtain ⟨w,ew,hw⟩ := hp u c
  let A := Cylinder.Part.enlarge c
  have cover (t) (x : A.obj t) (h : x.val ∉ u.dom.obj t) :
      ∃ θ : t.unop ⟶ ⦋n⦌, c.atMap θ = x.val := x.property.resolve_left h
  let f (t) (x : A.obj t) := if h : x.val ∈ u.dom.obj t then u.val _ h
    else E.map (cover t x h).choose.op w
  have old (t) (x : A.obj t) (h : x.val ∈ u.dom.obj t) : f t x = u.val _ h := dif_pos h
  have cell (t) (x : A.obj t) (θ) (e : c.atMap θ = x.val) : f t x = E.map θ.op w := by
    obtain ⟨x,hx⟩ := x
    change c.atMap θ = x at e
    subst x
    unfold f
    split
    next h => exact hw _ h
    next h =>
      have k := (cover t ⟨_,hx⟩ h).choose_spec
      exact congrArg (fun g : t.unop ⟶ ⦋n⦌ => E.map g.op w)
        (c.unique h k.symm).symm
  refine ⟨⟨A,fun {t} x h => f t ⟨x,h⟩,?_,?_⟩,
    ⟨fun _ _ e => .inl e,fun _ _ e => old _ _ e⟩,
    .inr ⟨𝟙 _,by rw [Cell.atMap,op_id,FunctorToTypes.map_id_apply]⟩⟩
  · intro t s φ x h
    let z : A.obj s := ⟨_,A.map φ h⟩
    change f s z = E.map φ (f t ⟨x,h⟩)
    by_cases hx : x ∈ u.dom.obj t
    · rw [old t ⟨x,h⟩ hx,old _ z (u.dom.map φ hx)]
      exact u.nat _ _ _
    obtain ⟨θ,e⟩ := cover t ⟨x,h⟩ hx
    have k : c.atMap (φ.unop ≫ θ) = z.val := (c.restrict θ φ).symm.trans (congrArg (M.map φ) e)
    rw [cell _ _ _ e,cell _ _ _ k,op_comp,FunctorToTypes.map_comp_apply]
    rfl
  intro t x h
  change p.app t (f t ⟨x,h⟩) = _
  by_cases hx : x ∈ u.dom.obj t
  · rw [old _ _ hx,u.lies]
  obtain ⟨θ,e⟩ := cover t ⟨x,h⟩ hx
  rw [cell _ _ _ e,FunctorToTypes.naturality,ew,← FunctorToTypes.naturality]
  exact congrArg (b.app _) e
end Part
end GLCFoundations.CoherentNerve.Cocones.Assembly
