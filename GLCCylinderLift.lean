import GLCCylinderPrism

/-! # Lifting a cylinder over a single base simplex -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {p : E ⟶ X} {b : M ⊗ I ⟶ X}

def Left (p : E ⟶ X) : Prop :=
  ∀ {n : ℕ} (i : Fin (n+1)) (a : (Λ[n+1,i.castSucc] : SSet) ⟶ E) (d : Δ[n+1] ⟶ X),
    a ≫ p = Λ[n+1,i.castSucc].ι ≫ d →
    ∃ w : Δ[n+1] ⟶ E, Λ[n+1,i.castSucc].ι ≫ w = a ∧ w ≫ p = d

structure Part (p : E ⟶ X) (b : M ⊗ I ⟶ X) where
  dom : (M ⊗ I : SSet).Subcomplex
  val : ∀ {t} (x : (M ⊗ I : SSet).obj t), x ∈ dom.obj t → E.obj t
  nat : ∀ {t s} (φ : t ⟶ s) x (h : x ∈ dom.obj t),
    val ((M ⊗ I : SSet).map φ x) (dom.map φ h) = E.map φ (val x h)
  lies : ∀ {t} x (h : x ∈ dom.obj t), p.app t (val x h) = b.app t x

namespace Part
variable (u v : Part p b)

instance : Preorder (Part p b) where
  le a d := ∃ h : a.dom ≤ d.dom, ∀ t x (j : x ∈ a.dom.obj t), d.val x (h t j) = a.val x j
  le_refl _ := ⟨le_rfl,fun _ _ _ => rfl⟩
  le_trans _ _ _ := by
    rintro ⟨h,u⟩ ⟨e,v⟩
    exact ⟨h.trans e,fun t x j => (v _ _ _).trans (u _ _ j)⟩

variable {A : M.Subcomplex} (c : Cell A n) (k : Fin (n+1))

theorem next (hp : Left p) (e : u.dom = c.stage (k.val+1)) :
    ∃ v : Part p b, u ≤ v ∧ v.dom = c.stage k := by
  let B := c.stage k
  have le : u.dom ≤ B := e.le.trans (c.stage_le _)
  let σ := c.stair k
  have ov (t) (x : (Δ[n+1] : SSet.{u}).obj t) :
      σ.app t x ∈ u.dom.obj t ↔ x ∈ Λ[n+1,k.castSucc].obj t := by
    rw [e]; exact c.step_meets k x
  let a : (Λ[n+1,k.castSucc] : SSet) ⟶ E := {
    app t x := u.val (σ.app t x.val) ((ov t _).mpr x.property)
    naturality := by
      intro t s φ
      funext x
      refine Eq.trans ?_ (u.nat φ _ ((ov t _).mpr x.property))
      exact congrArg (fun z : u.dom.obj s => u.val z.val z.property)
        (Subtype.ext (congrFun (σ.naturality φ) x.val) :
          (⟨σ.app s ((Δ[n+1] : SSet).map φ x.val),(ov _ _).mpr (Λ[n+1,k.castSucc].map φ x.property)⟩ : u.dom.obj s) = ⟨_,u.dom.map φ ((ov t _).mpr x.property)⟩) }
  obtain ⟨w,hw,ew⟩ := hp k a (σ ≫ b) (by
    apply NatTrans.ext
    funext t x
    exact u.lies _ _)
  have cover (t) (x : B.obj t) (h : x.val ∉ u.dom.obj t) : ∃ y, σ.app t y = x.val :=
    c.step_cover k _ x.property (by rwa [← e])
  let f (t) (x : B.obj t) :=
    if hx : x.val ∈ u.dom.obj t then u.val _ hx else w.app t (cover t x hx).choose
  have old (t) (x : B.obj t) (h : x.val ∈ u.dom.obj t) : f t x = u.val _ h := dif_pos h
  have cell (t) (x : B.obj t) (y) (hy : σ.app t y = x.val) : f t x = w.app t y := by
    obtain ⟨x,hx⟩ := x
    change σ.app t y = x at hy
    subst x
    unfold f
    split
    next h => exact congrFun (NatTrans.congr_app hw t) ⟨y,(ov _ _).mp h⟩ |>.symm
    next h =>
      exact congrArg (w.app t) (c.step_inj k (cover _ ⟨_,hx⟩ h).choose_spec
        (by rw [← e,(cover _ ⟨_,hx⟩ h).choose_spec]; exact h))
  refine ⟨⟨B,fun {t} x h => f t ⟨x,h⟩,?_,?_⟩,⟨le,fun _ _ h => old _ _ h⟩,rfl⟩
  · intro t s φ x h
    let z : B.obj s := ⟨_,B.map φ h⟩
    change f s z = E.map φ (f t ⟨x,h⟩)
    by_cases hx : x ∈ u.dom.obj t
    · rw [old t ⟨x,h⟩ hx,old _ z (u.dom.map φ hx)]
      exact u.nat _ _ _
    obtain ⟨y,hy⟩ := cover t ⟨x,h⟩ hx
    have hy' : σ.app s ((Δ[n+1] : SSet).map φ y) = z.val :=
      (congrFun (σ.naturality φ) y).trans (congrArg ((M ⊗ I : SSet).map φ) hy)
    rw [cell _ _ _ hy,cell _ _ _ hy']
    exact congrFun (w.naturality φ) y
  intro t x h
  change p.app t (f t ⟨x,h⟩) = b.app t x
  by_cases hx : x ∈ u.dom.obj t
  · rw [old _ _ hx,u.lies]
  obtain ⟨y,hy⟩ := cover t ⟨x,h⟩ hx
  rw [cell _ _ _ hy]
  exact (congrFun (NatTrans.congr_app ew t) y).trans (congrArg (b.app t) hy)

def enlarge (c : Cell A n) : M.Subcomplex where
  obj t x := x ∈ A.obj t ∨ ∃ θ : t.unop ⟶ ⦋n⦌, c.atMap θ = x
  map φ _ h := by
    rcases h with h|⟨θ,e⟩
    · exact .inl (A.map φ h)
    exact .inr ⟨_,(c.restrict θ φ).symm.trans (congrArg _ e)⟩

theorem add_cell (hp : Left p) (e : u.dom = slab A) :
    ∃ v : Part p b, u ≤ v ∧ v.dom = slab (enlarge c) := by
  have start : c.stage (n+1) = slab A := by
    apply le_antisymm _ (fun _ _ h => .inl h)
    rintro t x (h|⟨θ,_,h⟩)
    · exact h
    right
    intro j
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (x.2.down.toOrderHom j) with a|a
    · exact a
    exact (Nat.not_le_of_lt (show (θ.toOrderHom j).val < n+1 from (θ.toOrderHom j).isLt)
      (h j a)).elim
  have stop : c.stage 0 = slab (enlarge c) := by
    apply le_antisymm
    · rintro t x ((h|h)|⟨θ,e,_⟩)
      · exact .inl (.inl h)
      · exact .inr h
      exact .inl (.inr ⟨θ,e⟩)
    rintro t x ((h|⟨θ,e⟩)|h)
    · exact .inl (.inl h)
    · exact .inr ⟨θ,e,fun _ _ => Nat.zero_le _⟩
    exact .inl (.inr h)
  rw [← stop]
  suffices ∀ i, i ≤ n+1 → ∃ v : Part p b, u ≤ v ∧ v.dom = c.stage i from this _ (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨u,le_rfl,e.trans start.symm⟩
  | of_succ j h ih =>
    obtain ⟨v,uv,ev⟩ := ih
    obtain ⟨w,vw,ew⟩ := v.next c ⟨j,h⟩ hp ev
    exact ⟨w,uv.trans vw,ew⟩
end Part
end GLCFoundations.Cylinder
