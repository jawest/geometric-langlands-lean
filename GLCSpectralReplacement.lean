import GLCSpectralUnion

/-!
# Semifree replacements of arbitrary exterior dg modules

Iterate all-cell attachment from zero. The union hits cycles at stage
one, and a kernel cycle has its primitive one stage after it appears.
Compatible choices of null-homotopies at the stages give K-projectivity.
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

theorem union_qis (S : DGSequence k) (p : ∀ i, S.obj i ⟶ Y)
    (hp : ∀ i, S.inc i ≫ p (i+1) = p i)
    (hit : ∀ j, ∀ y ∈ Y.M.gr j, Y.M.diff y = 0 →
      ∃ x ∈ (S.obj 1).M.gr j, (S.obj 1).M.diff x = 0 ∧ (p 1).val x = y)
    (kill : ∀ i j, ∀ z ∈ (S.obj i).M.gr j, (S.obj i).M.diff z = 0 →
      ∀ y ∈ Y.M.gr (j-1), Y.M.diff y = (p i).val z →
      ∃ t ∈ (S.obj (i+1)).M.gr (j-1), (S.obj (i+1)).M.diff t = (S.inc i).val z) :
    qis k (unionDesc S p hp) := by
  constructor
  · intro j y hy dy
    obtain ⟨x,hx,dx,ex⟩ := hit j y hy dy
    refine ⟨seqOf S 1 x,⟨1,x,hx,rfl⟩,?_,0,Submodule.zero_mem _,?_⟩
    · exact (seqD_of S 1 x).trans (by rw [dx,map_zero])
    · rw [map_zero,zero_add,unionDesc_of,ex]
  · rintro j _ ⟨i,z,hz,rfl⟩ hd ⟨y,hy,dy⟩
    have dz : (S.obj i).M.diff z = 0 := by
      apply seqOf_injective S i
      rw [← seqD_of,map_zero]
      exact hd
    rw [unionDesc_of] at dy
    obtain ⟨t,ht,dt⟩ := kill i j z hz dz y hy dy
    exact ⟨seqOf S (i+1) t,⟨i+1,t,ht,rfl⟩,
      (seqD_of _ _ _).trans (by rw [dt,seqOf_next])⟩

abbrev emptyDG (K : Type u) [Field K] : DG K where
  V := Fin 0 → K
  M := {
    gr := fun _ => ⊤
    diff := 0
    act := 0
    up := fun _ _ _ => trivial
    down := fun _ _ _ => trivial
    dd := fun _ => rfl
    aa := fun _ => rfl
    da := fun _ => Subsingleton.elim _ _ }
  generate := fun _ _ _ h x => h 0 x trivial
  separate := fun _ _ _ _ => Subsingleton.elim _ _

theorem empty_null (K : Type u) [Field K] : nullTest (emptyDG K) := by
  intro B _ F
  refine ⟨⟨0,fun _ _ _ => Submodule.zero_mem _,by simp,?_⟩⟩
  intro x
  rw [show x = 0 from Subsingleton.elim _ _]
  simp

variable (A : DG k)

def startMap : emptyDG k ⟶ A :=
  ⟨0,fun _ _ _ => Submodule.zero_mem _,by simp,by simp⟩

def cellTower : ℕ → Σ T : DG k, T ⟶ A
  | 0 => ⟨emptyDG k, startMap A⟩
  | i+1 => ⟨nextStage (cellTower i).2,stepMap (cellTower i).2⟩

def cellSequence : DGSequence k where
  obj i := (cellTower A i).1
  inc i := stepIn (cellTower A i).2
  proj _ := LinearMap.fst k _ _
  retract _ _ := rfl
  graded _ _ _ h := h.1

def stageMap (i : ℕ) : (cellSequence A).obj i ⟶ A := (cellTower A i).2

theorem stage_compat (i : ℕ) : (cellSequence A).inc i ≫ stageMap A (i+1) = stageMap A i :=
  step_triangle (cellTower A i).2

abbrev replacement := dgUnion (cellSequence A)

def replacementMap : replacement A ⟶ A :=
  unionDesc (cellSequence A) (stageMap A) (stage_compat A)

theorem replacement_qis : qis k (replacementMap A) := by
  refine union_qis (cellSequence A) (stageMap A) (stage_compat A)
    (step_cycles (cellTower A 0).2) ?_
  intro i j z hz dz y hy dy
  obtain ⟨t,ht,dt,_⟩ := step_kill (cellTower A i).2 j z hz dz y hy dy
  exact ⟨t,ht,dt⟩

theorem replacement_null : nullTest (replacement A) := by
  classical
  refine union_null (cellSequence A) (empty_null k) ?_
  intro i B hB F H
  exact extend_primitive (stepCells (cellTower A i).2) F H hB

theorem replacement_source : KSource (replacement A) := null_source (replacement_null A)

open CategoryTheory.Limits
universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]
variable {I : Type u} [DecidableEq I] (F : I → DG k)

/-- The coproduct in the ordinary localization, with its actual injections. -/
def localizedSum :
    IsColimit (Cofan.mk (L.obj (dgSum F)) (fun i => L.map (dgIn F i))) :=
  dgSumLocalized L (R := fun i => replacement (F i)) (F := F)
    (fun i => replacement_source (F i)) (fun i => replacementMap (F i))
    (fun i => replacement_qis (F i))

/-- Finite factorization for all families, with both colimits in the localization. -/
theorem compact_all (n : ℤ) :
    Nonempty (IsColimit (Cofan.mk (L.obj (dgSum F)) (fun i => L.map (dgIn F i)))) ∧
    ∀ f : L.obj (freeAt n k) ⟶ L.obj (dgSum F), ∃ S : Finset I,
      ∃ t : Cofan (fun i : S => L.obj (F i.val)), Nonempty (IsColimit t) ∧
      ∃ g : L.obj (freeAt n k) ⟶ t.pt, ∃ u : t.pt ⟶ L.obj (dgSum F),
        (∀ i, t.inj i ≫ u = L.map (dgIn F i.val)) ∧ g ≫ u = f :=
  compact_family n L F (R := fun i => replacement (F i))
    (fun i => replacement_source (F i)) (fun i => replacementMap (F i))
    (fun i => replacement_qis (F i))

end
end GLCSpectral
