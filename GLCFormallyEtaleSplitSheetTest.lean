import GLCFormallyEtaleQuotientPowers
import Mathlib.RingTheory.Etale.Pi
import Mathlib.Algebra.TrivSqZeroExt

open TrivSqZeroExt
namespace GLCJet.EtaleAugmentation.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

abbrev A := TrivSqZeroExt ℚ ℚ
abbrev S := Fin 2 → A

local instance : Algebra.FormallyEtale A A := by
  constructor
  intro B _ _ I _
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun f => ⟨Algebra.ofId A B, Subsingleton.elim _ f⟩⟩

def firstSheet : S →+* A where
  toFun f := f 0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def residue : A →+* ℚ := (fstHom ℚ ℚ ℚ).toRingHom
def D : Ideal A := RingHom.ker residue
def J : Ideal S := D.comap firstSheet
def eps : A := ⟨0,1⟩

theorem J_power_eval (n : ℕ) : Ideal.map firstSheet (J ^ n) ≤ D ^ n := by
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono Ideal.map_comap_le _

theorem D_square : D^2 = ⊥ := by
  apply le_antisymm _ bot_le
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  have a0 : a.fst = 0 := ha
  have b0 : b.fst = 0 := hb
  exact Ideal.mem_bot.mpr (by
    ext <;> simp [fst_mul, snd_mul,a0,b0,op_smul_eq_smul])

theorem split_aug_surj : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap A S)) := by
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨z 0, ?_⟩
  change Ideal.Quotient.mk J (fun _ : Fin 2 => z 0) = Ideal.Quotient.mk J z
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  change residue (z 0-z 0) = 0
  rw [sub_self,map_zero]

/-- The first-sheet dual-number direction survives on the actual
target quotient at order one under the finite étale comparison. -/
theorem split_etale_keeps_nilpotent :
    formallyEtaleFiniteAugmentationEquiv J split_aug_surj 1 (Ideal.Quotient.mk _ eps) ≠ 0 := by
  intro h
  change Ideal.Quotient.mk (J^2) (fun _ : Fin 2 => eps) = 0 at h
  have h' := Ideal.mem_map_of_mem firstSheet (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have he : eps ∈ D^2 := J_power_eval 2 h'
  rw [D_square,Ideal.mem_bot] at he
  have bad : (1:ℚ) = 0 := congrArg (fun x : A => x.snd) he
  exact one_ne_zero bad

def secondSheet : S := fun i => if i = 1 then 1 else 0

theorem split_etale_other_sheet_removed (n : ℕ) :
    Ideal.Quotient.mk (J^(n+1)) secondSheet = 0 := by
  have hj : secondSheet ∈ J := by
    change residue (secondSheet 0) = 0
    simp [secondSheet]
  have hidem : secondSheet*secondSheet = secondSheet := by
    funext i
    change secondSheet i * secondSheet i = secondSheet i
    by_cases h : i = 1 <;> simp [secondSheet,h]
  have pow_eq (k : ℕ) : secondSheet^(k+1) = secondSheet := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hidem]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hm := Ideal.pow_mem_pow hj (n+1)
  rwa [pow_eq] at hm

end
end GLCJet.EtaleAugmentation.Test
