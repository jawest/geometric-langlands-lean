import GLCCylinderStair

/-! # Attach one staircase through a left horn -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {A : M.Subcomplex} (c : Cell A n)

def bottom (b : I.{u}.obj t) : Prop := ∀ j, b.down.toOrderHom j = 0

def slab (A : M.Subcomplex) : (M ⊗ I : SSet).Subcomplex where
  obj _ z := z.1 ∈ A.obj _ ∨ bottom z.2
  map φ _ h := h.imp (fun e => A.map φ e) (fun e j => e (φ.unop.toOrderHom j))

namespace Cell

def stage (k : ℕ) : (M ⊗ I : SSet).Subcomplex where
  obj t z := z ∈ (slab A).obj t ∨ ∃ θ : t.unop ⟶ ⦋n⦌, c.atMap θ = z.1 ∧
    ∀ j, z.2.down.toOrderHom j = 1 → k ≤ (θ.toOrderHom j).val
  map φ _ h := by
    rcases h with h|⟨θ,hθ,h⟩
    · exact .inl ((slab A).map φ h)
    exact .inr ⟨φ.unop ≫ θ,(c.restrict θ φ).symm.trans (congrArg (M.map φ) hθ),
      fun j => h (φ.unop.toOrderHom j)⟩

theorem stage_le (k : ℕ) : c.stage (k+1) ≤ c.stage k := by
  rintro t z (e|⟨θ,hθ,h⟩)
  · exact .inl e
  exact .inr ⟨θ,hθ,fun j hj => Nat.le_of_succ_le (h j hj)⟩

open Stair
variable (k : Fin (n+1))

def stair : Δ[n+1] ⟶ (M ⊗ I : SSet) where
  app _ x := (c.atMap (x.down ≫ coord k),ULift.up (x.down ≫ time k))
  naturality _ _ φ := by funext x; exact Prod.ext (c.restrict (x.down ≫ coord k) φ).symm rfl

theorem step_mem (x : (Δ[n+1] : SSet.{u}).obj t) :
    (c.stair k).app t x ∈ (c.stage k).obj t := by
  refine .inr ⟨x.down ≫ coord k,rfl,fun j => ?_⟩
  change Stair.bit k (x.down.toOrderHom j) = 1 → k.val ≤ (row k (x.down.toOrderHom j)).val
  unfold Stair.bit row
  split <;> simp; omega

theorem step_meets (x : (Δ[n+1] : SSet.{u}).obj t) :
    (c.stair k).app t x ∈ (c.stage (k.val+1)).obj t ↔ x ∈ Λ[n+1,k.castSucc].obj t := by
  refine Iff.trans ?_ (Stair.miss k (t := t) x.down).symm
  let θ := x.down ≫ coord k
  constructor
  · rintro (h|⟨ψ,hψ,h⟩) ⟨sur,j,hj,r⟩
    · rcases h with h|h
      · exact (c.fresh θ).mpr sur h
      have e : Stair.bit k (x.down.toOrderHom j) = 0 := h j
      rw [e] at hj
      contradiction
    obtain rfl : θ = ψ := c.unique ((c.fresh θ).mpr sur) hψ.symm
    have e : k.val+1 ≤ (row k (x.down.toOrderHom j)).val := h j hj
    rw [r] at e
    omega
  intro h
  by_cases u : c.atMap θ ∈ A.obj _
  · exact .inl (.inl u)
  refine .inr ⟨θ,rfl,fun j hj => ?_⟩
  change Stair.bit k (x.down.toOrderHom j) = 1 at hj
  change k.val+1 ≤ (row k (x.down.toOrderHom j)).val
  have ne : row k (x.down.toOrderHom j) ≠ k :=
    fun he => h ⟨(c.fresh θ).mp u,j,hj,he⟩
  rw [Stair.bit] at hj
  simp only [row,Ne,Fin.ext_iff] at ne ⊢
  split at hj
  · contradiction
  split at ne <;> split <;> omega

theorem step_inj {x y : (Δ[n+1] : SSet.{u}).obj t}
    (e : (c.stair k).app t x = (c.stair k).app t y)
    (h : (c.stair k).app t x ∉ (c.stage (k.val+1)).obj t) : x = y := by
  have hx : c.atMap (x.down ≫ coord k) ∉ A.obj _ := fun a => h (.inl (.inl a))
  have u : x.down ≫ coord k = y.down ≫ coord k := c.unique hx (congrArg Prod.fst e)
  have v : x.down ≫ time k = y.down ≫ time k := congrArg (fun z => z.2.down) e
  apply ULift.ext
  change (show t.unop ⟶ ⦋n+1⦌ from x.down) = y.down
  ext j : 3
  exact Stair.inject k (congrArg (fun r => r.toOrderHom j) u)
    (congrArg (fun r => r.toOrderHom j) v)

theorem step_cover (z : (M ⊗ I : SSet).obj t) (h : z ∈ (c.stage k).obj t)
    (ho : z ∉ (c.stage (k.val+1)).obj t) :
    ∃ y, (c.stair k).app t y = z := by
  obtain h|⟨θ,e,hθ⟩ := h
  · exact (ho (.inl h)).elim
  let b : Fin (t.unop.len+1) →o Fin 2 := z.2.down.toOrderHom
  have low (j) (hj : b j = 0) : (θ.toOrderHom j).val ≤ k.val := by
    by_contra! ha
    apply ho
    refine .inr ⟨θ,e,fun i hi => ?_⟩
    have hij : j ≤ i := le_of_not_gt fun h => by
      have he := b.monotone h.le
      change b i = 1 at hi
      rw [hi,hj] at he
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) he
    exact ha.trans_le (θ.toOrderHom.monotone hij)
  let r (j : Fin (t.unop.len+1)) : Fin (n+2) :=
    ⟨(θ.toOrderHom j).val + (b j).val,by have := (b j).isLt; change (b j).val < 2 at this; have e : (θ.toOrderHom j).val < n+1 := (θ.toOrderHom j).isLt; omega⟩
  let ψ : t.unop ⟶ ⦋n+1⦌ := SimplexCategory.Hom.mk ⟨r,fun i j h =>
    Nat.add_le_add (θ.toOrderHom.monotone h) (b.monotone h)⟩
  have u (j) : row k (r j) = θ.toOrderHom j ∧ Stair.bit k (r j) = b j := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (b j) with hj|hj
    · have hh := low j hj
      simp only [and_true,Stair.bit,row,r,hj,Fin.ext_iff,Fin.val_zero,Nat.add_zero,if_pos hh]
    have hh := hθ j hj
    have he : ¬(θ.toOrderHom j).val + 1 ≤ k.val := by omega
    simp only [and_true,Stair.bit,row,r,hj,Fin.ext_iff,Fin.val_one,if_neg he,Nat.add_sub_cancel]
  have a : ψ ≫ coord k = θ := by ext j : 3; exact (u j).1
  have d : ψ ≫ time k = z.2.down := by ext j : 3; exact (u j).2
  refine ⟨ULift.up ψ,Prod.ext ?_ (ULift.ext _ _ d)⟩
  exact (congrArg c.atMap a).trans e
end Cell

end GLCFoundations.Cylinder
