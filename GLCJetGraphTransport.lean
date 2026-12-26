import GLCJetGraphHorizontal
import GLCTripleJetsLocalFaces

/-! Comparison in the actual finite tensor quotients. The only uniqueness
input is at the direct-sum rank and the given order. -/
namespace GLCJet.GraphShear
open KaehlerDifferential
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable {m n : Type w} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {d : ℕ}
local notation "J" => LocalChart.Jets k A d
local notation "l" => LocalChart.left k A d
local notation "r" => LocalChart.right k A d

abbrev cut {e : ℕ} (h : e ≤ d) : J →+* LocalChart.Jets k A e :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

abbrev face (i j : Fin 3) : J →+* TripleChart.Jets k A d :=
  (TripleChart.edgeJet k A d i j).toRingHom

def cocycle (T : Matrix m m J) : Prop :=
  (face k A 0 1).mapMatrix T * (face k A 1 2).mapMatrix T = (face k A 0 2).mapMatrix T

def twist (H : Matrix n m A) (T : Matrix (m ⊕ n) (m ⊕ n) J) :=
  change (H.map l) (H.map r) T

theorem block_cocycle (P : Matrix m m J) (Q : Matrix n n J)
    (hp : cocycle k A P) (hq : cocycle k A Q) : cocycle k A (block P Q) := by
  unfold cocycle at *
  rw [map_block, map_block, map_block, block_mul, hp, hq]

theorem twist_cocycle (H : Matrix n m A) (T : Matrix (m ⊕ n) (m ⊕ n) J)
    (ht : cocycle k A T) : cocycle k A (twist k A H T) := by
  let atP (i : Fin 3) := H.map ((TripleChart.q k A d).comp (TripleChart.pointAt k A i))
  have edge (i j : Fin 3) : (face k A i j).mapMatrix (twist k A H T) =
      change (atP i) (atP j) ((face k A i j).mapMatrix T) := by
    have a : (H.map l).map (face k A i j) = atP i :=
      Matrix.ext fun b c => TripleChart.edgeJet_left k A d i j (H b c)
    have b : (H.map r).map (face k A i j) = atP j :=
      Matrix.ext fun b c => TripleChart.edgeJet_right k A d i j (H b c)
    rw [twist, map_change, a, b]
  unfold cocycle at *
  rw [edge, edge, edge, change_mul, ht]

theorem twist_cut {e : ℕ} (h : e ≤ d) (H : Matrix n m A) (T : Matrix (m ⊕ n) (m ⊕ n) J) :
    (cut k A h).mapMatrix (twist k A H T) = twist k A H ((cut k A h).mapMatrix T) := by
  rw [twist, map_change]
  rfl

theorem twist_normal (H : Matrix n m A) (T : Matrix (m ⊕ n) (m ⊕ n) J)
    (ht : (cut k A (Nat.zero_le d)).mapMatrix T = 1) :
    (cut k A (Nat.zero_le d)).mapMatrix (twist k A H T) = 1 := by
  have he : H.map (LocalChart.right k A 0) = H.map (LocalChart.left k A 0) := by
    apply Matrix.ext
    intro i j
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [Nat.zero_add, pow_one]
    exact one_smul_sub_smul_one_mem_ideal k (H i j)
  rw [twist_cut, ht, twist, he, change_one]

/-- For supplied normalized cocycles with prescribed first jets, horizontality
implies naturality whenever first-jet uniqueness holds at the sum rank. -/
theorem natural_of_unique (hd : 1 ≤ d)
    (unique : ∀ T W : Matrix (m ⊕ n) (m ⊕ n) J, cocycle k A T → cocycle k A W →
      (cut k A (Nat.zero_le d)).mapMatrix T = 1 → (cut k A (Nat.zero_le d)).mapMatrix W = 1 →
      (cut k A hd).mapMatrix T = (cut k A hd).mapMatrix W → T = W)
    (P : Matrix m m J) (Q : Matrix n n J)
    (hp : cocycle k A P) (hq : cocycle k A Q)
    (hp0 : (cut k A (Nat.zero_le d)).mapMatrix P = 1)
    (hq0 : (cut k A (Nat.zero_le d)).mapMatrix Q = 1)
    (U : Matrix m m (Ω[A⁄k])) (V : Matrix n n (Ω[A⁄k]))
    (hp1 : (cut k A hd).mapMatrix P = first k A U)
    (hq1 : (cut k A hd).mapMatrix Q = first k A V)
    (H : Matrix n m A) (hH : ∀ i j, errorForm k A U V H i j = 0) :
    Q * H.map r = H.map l * P := by
  have c := block_cocycle k A P Q hp hq
  have normal : (cut k A (Nat.zero_le d)).mapMatrix (block P Q) = 1 := by
    rw [map_block, hp0, hq0, block, Matrix.fromBlocks_one]
  apply (fixed_iff _ _ _ _).mp
  refine unique (twist k A H (block P Q)) (block P Q) (twist_cocycle k A H _ c) c (twist_normal k A H _ normal) normal ?_
  rw [twist_cut, map_block, hp1, hq1]
  exact (first_fixed_iff k A U V H).mpr hH

end
end GLCJet.GraphShear
