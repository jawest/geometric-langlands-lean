import GLCDualFinite

/-! # Full simplicial subsets on a vertex predicate -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open CoherentNerve.Right (arr)
variable {n m : ℕ} {X Y Z : SSet.{u}} {p : X ⟶ Y}

def pt (j : Fin (n+1)) := SimplexCategory.const ⦋0⦌ ⦋n⦌ j

def atV (x : X _⦋n⦌) (j : Fin (n+1)) : X _⦋0⦌ := X.map (pt j).op x

theorem point_map (x : X _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m+1)) :
    atV (X.map θ.op x) j = atV x (θ.toOrderHom j) := by
  unfold atV
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  rfl

theorem point_nat (x : X _⦋n⦌) (j : Fin (n+1)) :
    atV (p.app _ x) j = p.app _ (atV x j) :=
  (FunctorToTypes.naturality _ _ p (pt j).op x).symm

def full (P : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj t := {x | ∀ j : Fin (t.unop.len+1), P (atV (X := X) (n := t.unop.len) x j)}
  map {a b} θ x h j := by
    have e := point_map (X := X) (n := a.unop.len) x (arr θ.unop) j
    exact (congrArg P e).mpr (h _)

/-- Levelwise injectivity and the vertex criterion for membership in the image. -/
structure Emb (p : X ⟶ Y) : Prop where
  inj : ∀ {n : ℕ}, Function.Injective (p.app (op ⦋n⦌))
  lift : ∀ {n : ℕ} (z : Y _⦋n⦌), (∀ i, ∃ x, p.app (op ⦋0⦌) x = atV z i) →
    ∃ y, p.app _ y = z

theorem full_emb (P : X _⦋0⦌ → Prop) : Emb (full P).ι where
  inj := fun e => Subtype.ext e
  lift z h := by
    refine ⟨⟨z,fun j => ?_⟩,rfl⟩
    obtain ⟨x,e⟩ := h j
    rw [← e]
    have a : pt (0 : Fin 1) = 𝟙 _ := by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _
    have r : P (atV x.val 0) := x.property 0
    rw [atV,a,op_id,FunctorToTypes.map_id_apply] at r
    exact r

namespace Emb
variable (h : Emb p)

include h in
theorem opposite : Emb (Cones.revMap p) where
  inj := fun e => h.inj e
  lift {n} z e := by
    apply h.lift
    intro i
    have t : turn (pt i.rev) = pt i := by
      ext j : 3
      exact Fin.rev_rev i
    rw [atV,← t]
    exact e i.rev

include h in
theorem inner : InnerLift p := by
  intro m i l r w y e
  have good (j : Fin (m+3)) (hj : j ≠ i) (v : Fin (m+2)) :
      ∃ x, p.app _ x = atV y ((SimplexCategory.δ j).toOrderHom v) := by
    rw [← point_map]
    change ∃ x, p.app _ x = atV (Y.δ j y) v
    rw [e j hj]
    exact ⟨atV (w.face j hj) v,(point_nat _ _).symm⟩
  obtain ⟨x,hx⟩ := h.lift y (by
    intro j
    cases j using Fin.cases with
    | zero =>
      have t : (SimplexCategory.δ (Fin.last (m+2))).toOrderHom 0 = 0 := by
        simp [SimplexCategory.δ]
      exact t ▸ good _ (ne_of_gt r) 0
    | succ j =>
      have t : (SimplexCategory.δ (0 : Fin (m+3))).toOrderHom j = j.succ := by
        simp [SimplexCategory.δ]
      exact t ▸ good 0 (ne_of_lt l) j)
  refine ⟨x,fun j hj => h.inj ?_,hx⟩
  exact (FunctorToTypes.naturality _ _ p (SimplexCategory.δ j).op x).trans
    ((congrArg (Y.δ j) hx).trans (e j hj))

end Emb
end GLCFoundations.PerfectNerve
