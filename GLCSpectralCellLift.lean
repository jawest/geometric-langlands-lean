import GLCSpectralCellStep

/-!
# Extension of null-homotopies across semifree attachments

Acyclicity gives the primitive of F(e) − h(de) independently on each
new cell. The extension agrees strictly with the specified h on X.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

structure Primitive (F : X ⟶ Z) where
  h : X.V →ₗ[k] Z.V
  degree : ∀ j, ∀ x ∈ X.M.gr j, h x ∈ Z.M.gr (j-1)
  act : ∀ x, h (X.M.act x) = -Z.M.act (h x)
  eqn : ∀ x, Z.M.diff (h x) + h (X.M.diff x) = F.val x

def nullTest (A : DG k) : Prop :=
  ∀ {B : DG k}, acyclic B.M → ∀ F : A ⟶ B, Nonempty (Primitive F)

variable {f : X ⟶ Y} {I : Type u} [DecidableEq I] (c : I → Attachment f)

theorem attached_induction (R : (attached c).V → Prop) (hX : ∀ x, R ((oldLeg c).val x))
    (he : ∀ i, R (newGen c i)) (ha : ∀ x, R x → R ((attached c).M.act x))
    (hs : ∀ (a : k) x, R x → R (a • x)) (hp : ∀ x y, R x → R y → R (x+y))
    (x : (attached c).V) : R x := by
  obtain ⟨x,y⟩ := x
  have hr : R (0,y) := by
    induction y using DirectSum.induction_on with
    | zero => exact hX 0
    | add a b h₁ h₂ => simpa using hp _ _ h₁ h₂
    | of i a =>
      have hv : R (0,enter (sources c) i ε) := by
        have t := ha _ (he i)
        change R (X.M.act 0, -(dgSum (sources c)).M.act (enter (sources c) i 1)) at t
        rw [enter_act, map_zero] at t
        change R (0, -enter (sources c) i (sign k (-((c i).n+1)) • (ε * 1))) at t
        rw [mul_one, map_smul] at t
        simpa only [Prod.smul_mk, Prod.neg_mk, neg_zero, smul_zero, neg_smul, smul_neg, neg_neg, sign_twice] using
          hs (-sign k (-((c i).n+1))) _ t
      change R (0,enter (sources c) i a)
      rw [(coordinates k a _ _).mpr ⟨rfl,rfl⟩, map_add, map_smul, map_smul]
      simpa [newGen] using hp _ _ (hs a.fst _ (he i)) (hs a.snd _ hv)
  have h : R (x,0) := hX x
  simpa using hp _ _ h hr

variable (F : attached c ⟶ Z) (H : Primitive (oldLeg c ≫ F))

include H in
theorem extend_primitive (hZ : acyclic Z.M) :
    ∃ G : Primitive F, ∀ x, G.h ((oldLeg c).val x) = H.h x := by
  have ht (i : I) : ∃ t ∈ Z.M.gr ((c i).n-1),
      Z.M.diff t = F.val (newGen c i) - H.h (c i).z := by
    apply hZ
    · refine Submodule.sub_mem _ (F.property.1 _ _ (newGen_degree c i)) ?_
      simpa using H.degree _ _ (c i).hz
    · have e := H.eqn (c i).z
      rw [(c i).dz, map_zero, add_zero] at e
      rw [map_sub, ← F.property.2.2, newGen_diff, e]
      exact sub_self _
  choose t hd de using ht
  let q := collectMaps (X := Z) (sources c) (fun i => cell Z.M ((c i).n-1) (t i))
  have qdeg (j : ℤ) (y : (dgSum (sources c)).V) (hy : y ∈ (dgSum (sources c)).M.gr (j+1)) :
      q y ∈ Z.M.gr (j-1) := by
    apply collect_degree (X := Z) _ _ _ y hy
    intro i a h
    have r := cell_degree (X := Z) _ (hd i) (j+1 + -((c i).n+1)) a h
    rwa [show j+1 + -((c i).n+1) + ((c i).n-1) = j-1 by omega] at r
  have qe (i : I) (a : k[ε]) : q (enter (sources c) i a) = cell Z.M ((c i).n-1) (t i) a :=
    collect_enter (X := Z) (sources c) _ i a
  have qa (y : (dgSum (sources c)).V) : q ((dgSum (sources c)).M.act y) = Z.M.act (q y) := by
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | of i a =>
      change q ((dgSum (sources c)).M.act (enter (sources c) i a)) =
        Z.M.act (q (enter (sources c) i a))
      rw [enter_act, qe, qe]
      change cell Z.M ((c i).n-1) (t i) (sign k (-((c i).n+1)) • (ε * a)) = _
      have e : sign k ((c i).n+1) = sign k ((c i).n-1) := by
        rw [show (c i).n+1 = ((c i).n-1+1)+1 by omega, sign_succ, sign_succ, neg_neg]
      rw [sign_neg, e, map_smul]
      simp [cell, Z.M.aa, smul_comm (sign k ((c i).n-1)) a.fst, sign_twice]
  let g := H.h.coprod q
  have old (x : X.V) : g ((oldLeg c).val x) = H.h x := by
    change H.h x + q 0 = _
    rw [map_zero, add_zero]
  have ga (x : (attached c).V) : g ((attached c).M.act x) = -Z.M.act (g x) := by
    change H.h (X.M.act x.1) + q (-(dgSum (sources c)).M.act x.2) = -Z.M.act (H.h x.1 + q x.2)
    rw [H.act, map_neg, qa, map_add]
    abel
  refine ⟨⟨g,fun j x hx => Submodule.add_mem _ (H.degree _ _ hx.1) (qdeg j _ hx.2),ga,?_⟩,old⟩
  apply attached_induction c
  · intro x
    rw [old, ← (oldLeg c).property.2.2, old]
    exact H.eqn x
  · intro i
    have e : g (newGen c i) = t i := by
      change H.h 0 + q (enter (sources c) i 1) = _
      rw [map_zero, zero_add, qe]
      simp [cell]
    rw [e, de, newGen_diff, old, sub_add_cancel]
  · intro x hx
    rw [ga, map_neg, Z.M.da, neg_neg, (attached c).M.da, map_neg, ga, neg_neg,
      ← map_add, hx, F.property.2.1]
  · intro a x hx
    simp only [map_smul, ← smul_add, hx]
  · intro x y hx hy
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]

theorem attached_null (h : nullTest X) : nullTest (attached c) := by
  intro B hB F
  obtain ⟨H⟩ := h hB (oldLeg c ≫ F)
  exact ⟨(extend_primitive c F H hB).choose⟩

end
end GLCSpectral
