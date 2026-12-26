import GLCAmitsurGaussianTest

/-! A family on the Gaussian cover with identity differentials in degrees
0 and 2. The binary coefficient at (q+2,q) is a scalar profile times
the signed face from the zero-differential regression. -/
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

abbrev D := diagramOf B disks
abbrev W := tensorActions B disks

theorem live (a : i ⟶ j) : (D.map a).f 0 ≠ 0 := GLCAmitsurGaussianTest.live a

theorem disk_d (m : ℕ) : disks.d m (m+1) =
    if m = 0 ∨ m = 2 then 𝟙 (disks.X m) else 0 := by
  unfold disks
  rw [CochainComplex.of_d]
  rfl

theorem stage_d (i : SimplexCategory) (m : ℕ) : (D.obj i).d m (m+1) =
    if m = 0 ∨ m = 2 then 𝟙 ((D.obj i).X m) else 0 := by
  let L := tensorFunctor (scalarObj (A := ℚ) (B := B) i.len)
  change L.map (disks.d m (m+1)) = if _ then 𝟙 (L.obj (disks.X m)) else 0
  rw [disk_d]
  split <;> simp

/-- The relation on the first two entries and vanishing at 2 make
the even degree −2 column closed. No support bound on the tail. -/
structure Profile where
  atRow : ℕ → ℚ
  equal : atRow 0 = atRow 1
  zero : atRow 2 = 0

variable (r : Profile)

def pair (a : i ⟶ j) (b : j ⟶ k) : Entries (D.obj i) (D.obj k) :=
  fun m n => if n+2 = m then r.atRow n • (flipped.val i.len j.len k.len •
    (D.map (a ≫ b)).f 0) else 0

theorem pair_closed (a : i ⟶ j) (b : j ⟶ k) (q : ℕ) :
    pair r a b (q+1) (q-1) ≫ (D.obj k).d (q-1) q =
      (D.obj i).d (q+1) (q+2) ≫ pair r a b (q+2) q := by
  cases q with
  | zero =>
    rw [stage_d i 1]
    simp [pair]
  | succ n =>
    rw [Nat.succ_sub_one, stage_d k n, stage_d i (n+2)]
    by_cases h : n = 0
    · subst n; simp [pair, r.equal]
    by_cases e : n = 2
    · subst n; simp [pair, r.zero]
    rw [if_neg (by omega), if_neg (by omega), Limits.comp_zero, Limits.zero_comp]

def family : Family D D where
  app i := 𝟙 (D.obj i)
  squares := (stationaryFamily (𝟙 D)).squares
  binary := { face := fun a b => {
    hom := pair r a b
    zero := fun _ _ h => if_neg h
    comm := by
      intro q
      rw [paste_hom, pair_closed, sub_self]
      simp [stationaryFamily] } }
  left := by intros; funext m n; simp [pair, flipped.left]
  right := by intros; funext m n; simp [pair, flipped.right]

theorem op_scalar (a : i ⟶ j) (m n : ℕ) (x : GLCAmitsurCofaceAlgebra.power ℚ B (i.len+1)) :
    (W.act i x).f m ≫ (D.map a).f 0 =
      (D.map a).f 0 ≫ (W.act j (changeOf ℚ B a x)).f n :=
  congrArg (fun f => f.f 0) (W.natural a x)

theorem scalar : coordinates (family r) ∈ compatible W W := by
  refine ⟨?_,fun _ _ _ => Submodule.zero_mem _,?_⟩
  · intro i
    change diagonal (𝟙 (D.obj i)) ∈ along W W (𝟙 i)
    rw [along_iff]
    intro x m n
    by_cases e : m = n
    · subst n
      rw [diagonal_apply, HomologicalComplex.id_f, Category.id_comp,
        Category.comp_id, change_id]
    · simp [diagonal, e]
  · intro i j k a b
    change pair r a b ∈ along W W (a ≫ b)
    rw [along_iff]
    intro x m n
    by_cases e : n+2 = m
    · unfold pair
      rw [if_pos e, Linear.comp_smul, Linear.comp_smul,
        Linear.smul_comp, Linear.smul_comp, op_scalar]
    · simp [pair, e]

def value := scalarClass W W (family r) (scalar r)

theorem read_defect (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) (q : ℕ) :
    defect (family r).binary a b c (q+2) q =
      r.atRow q • (alternating flipped i.len j.len k.len l.len •
        (D.map (a ≫ b ≫ c)).f 0) := by
  simp only [defect, family, pair, if_true, alternating, Linear.comp_smul,
    Linear.smul_comp, Functor.map_comp, HomologicalComplex.comp_f,
    Category.assoc, sub_smul, add_smul, smul_sub, smul_add]
  rfl

theorem signed (q : ℕ) :
    defect (family r).binary α β γ (q+2) q =
      r.atRow q • ((2 : ℚ) • (D.map (α ≫ β ≫ γ)).f 0) := by
  rw [read_defect]
  have h : alternating flipped 0 1 2 3 = 2 := by
    norm_num [alternating, flipped, unitFaces, coboundary]
  exact congrArg (fun x : ℚ => r.atRow q • (x • (D.map (α ≫ β ≫ γ)).f 0)) h

/-- No possible degree −3 primitive can change the tail. -/
theorem necessary (h : Extends W W (value r)) (q : ℕ) (hq : 4 ≤ q) :
    r.atRow q = 0 := by
  obtain ⟨t,_⟩ := (zero_iff W W α β γ (family r) (scalar r)).mp
    ((extends_iff W W _).mp h α β γ)
  have e := t.comm q
  have d : (D.obj ⦋3⦌).d (q-1) q = 0 := by
    obtain ⟨p,rfl⟩ : ∃ p, q = p+1 := ⟨q-1, by omega⟩
    rw [Nat.add_sub_cancel, stage_d, if_neg (by omega)]
  rw [signed, dThree, d, stage_d, if_neg (by omega), Limits.comp_zero, Limits.zero_comp,
    add_zero] at e
  exact smul_left_injective ℚ (smul_ne_zero (by norm_num : (2 : ℚ) ≠ 0)
    (live (α ≫ β ≫ γ))) (e.trans (zero_smul _ _).symm)

end
end GLCAmitsurGaussianDisk
