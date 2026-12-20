import GLCApexNetBase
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

variable {d : K ⟶ S} {x : Local d} {p : P ⟶ Index K}

namespace Draft
instance draftPreorder : Preorder (Draft x p) where
  le a b := ∃ h : a.dom ≤ b.dom, ∀ t z (j : z ∈ a.dom.obj t) i l,
    b.val z (h t j) i l = a.val z j i l
  le_refl _ := ⟨le_rfl,fun _ _ _ _ _ => rfl⟩
  le_trans _ _ _ := by
    rintro ⟨h,u⟩ ⟨e,v⟩
    exact ⟨h.trans e,fun t z j i l => (v _ _ _ i l).trans (u t z j i l)⟩

variable (a : Draft x p)

theorem val_eq {z y : P.obj t} (h : z ∈ a.dom.obj t) (k : y ∈ a.dom.obj t)
    i (l : i ≤ first p z) (r : i ≤ first p y) (e : z = y) :
    a.val z h i l = a.val y k i r := by subst y; rfl

def wall (c : Cell a.dom (n+1)) : Shell (U d (first p c.x)) n where
  face j := a.val (P.δ j c.x) (c.small (Nat.lt_succ_self _) _) _ (step p _ c.x)
  compat := by
    cases n with
    | zero => trivial
    | succ n =>
      intro i j h
      change (U d _).map _ _ = (U d _).map _ _
      rw [← a.nat,← a.nat]
      exact a.val_eq _ _ _ _ _ (SSet.δ_comp_δ_apply h c.x)

theorem based (c : Cell a.dom (n+1)) (j : Fin (n+1)) :
    start ((a.wall c).face j.succ) = x.atW (first p c.x) := by
  unfold start wall
  dsimp only
  rw [← a.nat,a.base]
  exact x.at_eq _ le_rfl (by change first p (start (P.δ j.succ c.x)) = _
                             rw [start_face,first_start])

theorem solve (c : Cell a.dom n) :
    ∃ z : U d (first p c.x) _⦋n⦌, start z = x.atW (first p c.x) ∧
      ∀ {t} (θ : t.unop ⟶ ⦋n⦌) (h : c.atMap θ ∈ a.dom.obj t),
        a.val _ h _ (step p θ.op c.x) = (U d (first p c.x)).map θ.op z := by
  cases n with
  | zero =>
    exact ⟨_,start_zero _,fun θ h => ((c.fresh θ).mpr
      (fun _ => ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩) h).elim⟩
  | succ n =>
    obtain ⟨z,e,hz⟩ := fill (anchored_of_initial (x.initial _)) (a.wall c) (a.based c)
    refine ⟨z,e,?_⟩
    intro t θ h
    have g : ¬ Function.Surjective θ.toOrderHom := fun r => (c.fresh θ).mpr r h
    obtain ⟨j,hj⟩ := not_forall.mp g
    let f := SimplexCategory.factor_δ (Right.arr θ) j
    have k : f ≫ SimplexCategory.δ j = θ :=
      SimplexCategory.factor_δ_spec (Right.arr θ) j (fun i r => hj ⟨i,r⟩)
    have b := a.nat f.op (P.δ j c.x) (c.small (Nat.lt_succ_self _) _) _ (step p _ c.x)
    refine (a.val_eq _ _ _ _ _ ?_).trans
      (b.trans ((congrArg ((U d _).map f.op) (hz j).symm).trans ?_))
    · change P.map θ.op c.x = P.map f.op (P.map _ c.x)
      rw [← FunctorToTypes.map_comp_apply,← op_comp,k]
    change (U d _).map f.op ((U d _).map _ z) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,k]

end Draft

end GLCFoundations.ApexNet
