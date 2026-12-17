import GLCSpectralCompactTest

/-!
# Attaching a family of exterior dg cells

For a map f : X → Y, a generator in degree n may have differential z
and image y precisely when dz = 0 and dy = f(z). Use the signed cone of
a map from a sum of free modules on the z's. The new coordinate is
shifted by one and its ε action acquires a minus sign.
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

abbrev dgCone (u : Z ⟶ X) : DG k where
  V := X.V × Z.V
  M := mixedCone u
  generate := by
    rintro R hz ha hg ⟨x,y⟩
    have h1 : R (x,0) := by
      apply X.generate (fun t => R (t,0)) hz _ _ x
      · intro a b u v
        simpa using ha _ _ u v
      · exact fun j a h => hg j _ ⟨h, Submodule.zero_mem _⟩
    have h2 : R (0,y) := by
      apply Z.generate (fun t => R (0,t)) hz _ _ y
      · intro a b u v
        simpa using ha _ _ u v
      · exact fun j b h => hg (j-1) _ ⟨Submodule.zero_mem _, by simpa⟩
    simpa using ha _ _ h1 h2
  separate := by
    rintro j ⟨x,y⟩ ⟨hx,hy⟩ h
    refine Prod.ext (X.separate j x hx ?_) (Z.separate (j+1) y hy ?_)
    · exact fun l hl => h (l.comp (LinearMap.fst k _ _)) (fun i hi _ hu => hl i hi _ hu.1)
    · exact fun l hl => h (l.comp (LinearMap.snd k _ _))
        (fun i hi _ hu => hl (i+1) (by omega) _ hu.2)

def coneLeg (u : Z ⟶ X) : X ⟶ dgCone u :=
  ⟨LinearMap.inl k _ _, fun _ _ hx => ⟨hx, Submodule.zero_mem _⟩,
    by intro x; simp [dgCone, mixedCone], by intro x; simp [dgCone, mixedCone]⟩

structure Attachment (f : X ⟶ Y) where
  n : ℤ
  z : X.V
  hz : z ∈ X.M.gr (n+1)
  dz : X.M.diff z = 0
  y : Y.V
  hy : y ∈ Y.M.gr n
  dy : Y.M.diff y = f.val z

variable {f : X ⟶ Y} {I : Type u} [DecidableEq I] (c : I → Attachment f)

abbrev sources (i : I) := freeAt ((c i).n+1) k

def attachMap : dgSum (sources c) ⟶ X :=
  dgDesc _ (fun i => degreeRep ((c i).n+1)
    ⟨(c i).z, (zdeg_iff _ _).mpr ⟨(c i).hz,(c i).dz⟩⟩)

theorem attachMap_apply (i : I) (a : k[ε]) :
    (attachMap c).val (enter (sources c) i a) = cell X.M ((c i).n+1) (c i).z a := by
  unfold attachMap dgDesc
  rw [collect_enter]
  change cell (translated ((c i).n+1) X).M 0 (c i).z a = _
  simp [cell, translated, sign]

abbrev attached := dgCone (attachMap c)

abbrev oldLeg : X ⟶ attached c := coneLeg (attachMap c)

def newGen (i : I) : (attached c).V := (0, enter (sources c) i 1)

theorem newGen_degree (i : I) : newGen c i ∈ (attached c).M.gr (c i).n := by
  refine ⟨Submodule.zero_mem _, enter_gr _ _ _ _ ?_⟩
  change (1 : k[ε]) ∈ part k ((c i).n+1 + -((c i).n+1))
  rw [add_neg_cancel]
  exact (generators k).1

theorem newGen_diff (i : I) :
    (attached c).M.diff (newGen c i) = (oldLeg c).val (c i).z := by
  change (X.M.diff 0 + (attachMap c).val (enter (sources c) i 1),
    -(dgSum (sources c)).M.diff (enter (sources c) i 1)) = ((c i).z,0)
  rw [map_zero, zero_add, attachMap_apply, enter_diff]
  simp [cell, sources, freeAt, translated, regular, dA]

theorem newGen_diff_act (i : I) :
    (attached c).M.diff ((attached c).M.act (newGen c i)) =
      -(oldLeg c).val (X.M.act (c i).z) := by
  rw [(attached c).M.da, newGen_diff, (oldLeg c).property.2.1]

def attachHomotopy : (dgSum (sources c)).V →ₗ[k] Y.V :=
  collectMaps (X := Y) (sources c) (fun i => cell Y.M (c i).n (c i).y)

theorem attachHomotopy_apply (i : I) (a : k[ε]) :
    attachHomotopy c (enter (sources c) i a) = cell Y.M (c i).n (c i).y a :=
  collect_enter (X := Y) (sources c) _ i a

theorem attachHomotopy_degree (j : ℤ) (x : (dgSum (sources c)).V)
    (hx : x ∈ (dgSum (sources c)).M.gr (j+1)) : attachHomotopy c x ∈ Y.M.gr j := by
  apply collect_degree (X := Y) _ _ _ x hx
  intro i a ha
  have h := cell_degree (X := Y) _ (c i).hy (j+1 + -((c i).n+1)) a ha
  rwa [show j+1 + -((c i).n+1) + (c i).n = j by omega] at h

theorem attachHomotopy_act (x : (dgSum (sources c)).V) :
    attachHomotopy c ((dgSum (sources c)).M.act x) = -Y.M.act (attachHomotopy c x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, neg_zero]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | of i a =>
    change attachHomotopy c ((dgSum (sources c)).M.act (enter (sources c) i a)) = _
    rw [enter_act, attachHomotopy_apply]
    change cell Y.M (c i).n (c i).y (sign k (-((c i).n+1)) • (ε * a)) =
      -Y.M.act (attachHomotopy c (enter (sources c) i a))
    rw [attachHomotopy_apply, sign_neg, sign_succ, map_smul]
    simp [cell, Y.M.aa, smul_comm (sign k (c i).n) a.fst, sign_twice]

theorem attachHomotopy_diff (x : (dgSum (sources c)).V) :
    Y.M.diff (attachHomotopy c x) + attachHomotopy c ((dgSum (sources c)).M.diff x) =
      f.val ((attachMap c).val x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, add_zero]
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  | of i a =>
    change Y.M.diff (attachHomotopy c (enter (sources c) i a)) +
      attachHomotopy c ((dgSum (sources c)).M.diff (enter (sources c) i a)) =
      f.val ((attachMap c).val (enter (sources c) i a))
    rw [enter_diff, attachHomotopy_apply, attachHomotopy_apply, attachMap_apply]
    simp [cell, sources, freeAt, translated, regular, dA, (c i).dy, Y.M.da,
      sign_succ, f.property.2.1]

def attachDesc : attached c ⟶ Y :=
  ⟨f.val.coprod (attachHomotopy c), by
    refine ⟨fun j x hx => Submodule.add_mem _ (f.property.1 j _ hx.1)
      (attachHomotopy_degree c j _ hx.2), ?_, ?_⟩
    · rintro ⟨x,y⟩
      change f.val (X.M.act x) + attachHomotopy c (-(dgSum (sources c)).M.act y) =
        Y.M.act (f.val x + attachHomotopy c y)
      rw [map_neg, attachHomotopy_act, neg_neg, f.property.2.1, map_add]
    · rintro ⟨x,y⟩
      change f.val (X.M.diff x + (attachMap c).val y) +
        attachHomotopy c (-(dgSum (sources c)).M.diff y) = Y.M.diff (f.val x + attachHomotopy c y)
      rw [map_add, map_neg, f.property.2.2, ← attachHomotopy_diff, map_add, add_assoc,
        add_assoc, add_neg_cancel, add_zero]⟩

theorem attachDesc_old : oldLeg c ≫ attachDesc c = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change f.val x + attachHomotopy c 0 = f.val x
  rw [map_zero, add_zero]

theorem attachDesc_new (i : I) : (attachDesc c).val (newGen c i) = (c i).y := by
  change f.val 0 + attachHomotopy c (enter (sources c) i 1) = _
  rw [map_zero, zero_add, attachHomotopy_apply]
  simp [cell]

end
end GLCSpectral
