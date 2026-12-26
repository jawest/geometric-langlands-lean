import GLCAmitsurGaussianDisk

/-! Only rows q ≥ 4 obstruct this family. Rows 0 and 1 are the two
contributions of one degree −3 entry. Row 3 uses a second entry. -/
open CategoryTheory Simplicial
namespace GLCAmitsurGaussianDisk
open GLCAmitsurGaussian GLCAmitsurCohomologyRows GLCAmitsurBarCycles
  GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurBarObstruction
  GLCAmitsurNaturalityTriple GLCAmitsurNaturalityTriple.Test
  GLCAmitsurNaturalityCell GLCAmitsurBarTwo GLCAmitsurCanonicalDiagram
open SimplexCategory (δ)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] cover_nontrivial cover_flat
variable {i j k l : SimplexCategory}
local notation "α" => δ (n := 0) 0
local notation "β" => δ (n := 1) 0
local notation "γ" => δ (n := 2) 0

variable (r : Profile)

def liftPair (a : i ⟶ j) (b : j ⟶ k) : Entries (D.obj i) (D.obj k) :=
  fun m n => if n+3 = m then
    (if n = 0 then r.atRow 0 else if n = 2 then r.atRow 3 else 0) •
      (flipped.val i.len j.len k.len • (D.map (a ≫ b)).f 0)
    else 0

theorem support (a : i ⟶ j) (b : j ⟶ k) : Supported (-3) (liftPair r a b) := by
  intro m n h
  exact if_neg (by omega)

def correction : layer W W (-1) :=
  ⟨⟨(0, 0, fun _ _ _ a b => liftPair r a b), by
    refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ _ a b => support r a b, fun _ => rfl, ?_, ?_⟩
    · intros; funext m n; simp [liftPair, flipped.left]
    · intros; funext m n; simp [liftPair, flipped.right]⟩, by
    refine ⟨fun _ => Submodule.zero_mem _, fun _ _ _ => Submodule.zero_mem _, ?_⟩
    intro i j k a b
    change liftPair r a b ∈ along W W (a ≫ b)
    rw [along_iff]
    intro x m n
    by_cases e : n+3 = m
    · unfold liftPair
      rw [if_pos e, Linear.comp_smul, Linear.comp_smul,
        Linear.smul_comp, Linear.smul_comp, op_scalar]
    · simp [liftPair, e]⟩

theorem lifted (h : ∀ q, 4 ≤ q → r.atRow q = 0) (a : i ⟶ j) (b : j ⟶ k) :
    vertical true (liftPair r a b) = pair r a b := by
  funext m n
  by_cases e : n+2 = m
  · subst m
    change liftPair r a b (n+2) (n-1) ≫ (D.obj k).d (n-1) n +
      (D.obj i).d (n+2) (n+2+1) ≫ liftPair r a b (n+2+1) n = _
    rw [stage_d i (n+2)]
    cases n with
    | zero => simp [liftPair, pair]
    | succ n =>
      rw [Nat.succ_sub_one, stage_d k n]
      by_cases p : n = 0
      · subst n; simp [liftPair, pair, r.equal]
      by_cases q : n = 2
      · subst n; simp [liftPair, pair]
      have z : r.atRow (n+1) = 0 := by
        by_cases l : n = 1
        · subst n; exact r.zero
        exact h _ (by omega)
      rw [if_neg (by omega), if_neg (by omega), Limits.comp_zero, Limits.zero_comp]
      simp [pair, z]
  rw [vert_support true (support r a b) m n (by omega)]
  exact (if_neg e).symm

/-- A full normalized total boundary, supported in the pair column. -/
theorem strict_identity (h : ∀ q, 4 ≤ q → r.atRow q = 0) :
    value r = send B (𝟙 disks) := by
  unfold value send
  apply (scalar_eq _ _ _ _ _ _).mpr
  refine ⟨correction r, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    change vertical true (0 : Entries (D.obj i) (D.obj i)) = diagonal (𝟙 (D.obj i)) -
      diagonal (((GLCAmitsurCanonicalCosimplicial.cosimplicialFunctor (B := B)).map
        (𝟙 disks)).app i)
    rw [CategoryTheory.Functor.map_id, map_zero]
    exact (sub_self _).symm
  · funext i j a
    change hZero D D 0 i j a - vertical false (0 : Entries (D.obj i) (D.obj j)) = 0 - 0
    simp [hZero]
  · funext i j k a b
    change vertical true (liftPair r a b) - hOne D D 0 i j k a b = pair r a b - 0
    rw [lifted r h]
    simp [hOne]

theorem criterion : Extends W W (value r) ↔ ∀ q, 4 ≤ q → r.atRow q = 0 := by
  refine ⟨necessary r, fun h => ?_⟩
  rw [strict_identity r h]
  exact GLCAmitsurBarPrism.base_extends B _

theorem image : Extends W W (value r) ↔
    value r ∈ LinearMap.range (sectionQ B disks disks) := by
  constructor
  · intro e
    exact ⟨(nulls disks disks).mkQ (𝟙 disks), (strict_identity r ((criterion r).mp e)).symm⟩
  · rintro ⟨w,hw⟩
    obtain ⟨f,rfl⟩ := (nulls disks disks).mkQ_surjective w
    rw [← hw, section_mk]
    exact GLCAmitsurBarPrism.base_extends B _

def sample (t : ℚ) : Profile where
  atRow q := if q = 2 then 0 else if q ≤ 3 then 1 else t
  equal := rfl
  zero := rfl

theorem test (t : ℚ) : Extends W W (value (sample t)) ↔ t = 0 := by
  rw [criterion]
  constructor
  · exact fun h => h 4 (by decide)
  · intro e q hq
    simp only [sample, if_neg (show q ≠ 2 by omega), if_neg (show ¬ q ≤ 3 by omega), e]

theorem positive : value (sample 0) ≠ 0 := by
  rw [strict_identity _ ((criterion _).mp ((test 0).mpr rfl))]
  intro e
  have z : send B (𝟙 disks) = send B (0 : disks ⟶ disks) := by
    rw [e, ← section_mk, map_zero, map_zero]
  obtain ⟨t⟩ := (GLCAmitsurBarLinear.send_iff coeff coeff_one _ _).mp z
  have h := t.comm 4
  rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 4 (4+1) from rfl), prevD_nat,
    disk_d 4, disk_d 3] at h
  simp only [if_neg (by decide : ¬ ((4 : ℕ) = 0 ∨ 4 = 2)),
    if_neg (by decide : ¬ ((3 : ℕ) = 0 ∨ 3 = 2)), Limits.comp_zero, Limits.zero_comp,
    HomologicalComplex.zero_f_apply, HomologicalComplex.id_f, add_zero] at h
  exact one_ne_zero (show (1 : ℚ) = 0 from congrArg (fun z => z (1 : ℚ)) h)

/-- The allowed defect is genuinely nonzero. A zero filler cannot work. -/
theorem required : Nonempty (Ternary W W (family (sample 0))) ∧
    ∀ t : Tetrahedron (family (sample 0)).binary α β γ, t.hom 3 0 ≠ 0 ∧ t.hom 5 2 ≠ 0 := by
  refine ⟨(simultaneous W W _ (scalar _)).mp ((extends_iff W W _).mp ((test 0).mpr rfl)), ?_⟩
  intro t
  have hn : (2 : ℚ) • (D.map (α ≫ β ≫ γ)).f 0 ≠ 0 :=
    smul_ne_zero (by norm_num) (live _)
  constructor
  · intro z
    have e := t.comm 0
    have d : (D.obj ⦋3⦌).d 0 0 = 0 := (D.obj ⦋3⦌).shape _ _ (by decide)
    rw [signed, dThree, z, d, Limits.comp_zero, Limits.comp_zero, add_zero] at e
    exact hn ((one_smul ℚ _).symm.trans e)
  · intro z
    have e := t.comm 3
    rw [signed, dThree, z, stage_d ⦋0⦌ 5, if_neg (by decide), Limits.zero_comp, Limits.zero_comp,
      add_zero] at e
    exact hn ((one_smul ℚ _).symm.trans e)

/-- The two profiles agree even on the first four full rows of every
binary operator, beyond having the same identity and track data. -/
theorem same_low (a : i ⟶ j) (b : j ⟶ k) (q : ℕ) (hq : q ≤ 3) :
    ((family (sample 0)).binary.face a b).hom (q+2) q =
      ((family (sample 1)).binary.face a b).hom (q+2) q := by
  simp [family, pair, sample, hq]

theorem wrong : value (sample 1) ∉ LinearMap.range (sectionQ B disks disks) :=
  fun h => one_ne_zero ((test 1).mp ((image _).mpr h))

end
end GLCAmitsurGaussianDisk
