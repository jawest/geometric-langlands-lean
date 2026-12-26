import GLCJetReverseComparison
import Mathlib.Algebra.TrivSqZeroExt

/-! The two infinitesimal steps of a directed path retain the mixed term.
Their joint augmentation ideal has cube zero, so these are actual maps out
of the total order-two quotient. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open SecondDiagonal TrivSqZeroExt
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

abbrev Dual (A : Type) := TrivSqZeroExt A A
abbrev Box (A : Type) := Dual (Dual A)

def step {S : Type} [CommRing S] [Algebra k S] (f : A →ₐ[k] S) (X : Derivation k A A) :
    A →ₐ[k] Dual S where
  toFun a := ⟨f a, f (X a)⟩
  map_zero' := by change (⟨f 0, f (X 0)⟩ : Dual S) = ⟨0,0⟩; simp
  map_one' := by change (⟨f 1, f (X 1)⟩ : Dual S) = ⟨1,0⟩; simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add f a b
    · change f (X (a+b)) = f (X a) + f (X b)
      simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul f a b
    · change f (X (a*b)) = f a * f (X b) + f (X a) * f b
      simp [Derivation.leibniz,mul_comm]
  commutes' a := by
    change (⟨f (algebraMap k A a), f (X (algebraMap k A a))⟩ : Dual S) =
      ⟨algebraMap k S a,0⟩
    simp

def path (X Y : Derivation k A A) : A →ₐ[k] Box A := step (step (AlgHom.id k A) X) Y

variable (X Y : Derivation k A A)

def walk := threeMap k A (C := Box A) (path (0 : Derivation k A A) 0) (path X 0) (path X Y)

def origin (k A : Type) [CommRing k] [CommRing A] [Algebra k A] : Box A →ₐ[k] A :=
  (fstHom k A A).comp (fstHom k (Dual A) (Dual A))

theorem walk_center : (origin k A).comp (walk X Y) = collapse k A := by
  apply Algebra.TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [AlgHom.comp_apply,walk,threeMap_tmul,collapse_tmul,map_mul,map_mul]
    rfl
  | add b c hb hc =>
    simpa only [tmul_add, map_add] using congrArg₂ (· + ·) hb hc

theorem box_cube (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    RingHom.ker (origin k A).toRingHom ^ 3 ≤ ⊥ := by
  let I := RingHom.ker (origin k A).toRingHom
  change I ^ 3 ≤ ⊥
  rw [Submodule.pow_succ (n := 2),Submodule.pow_succ (n := 1),Submodule.pow_one]
  apply Submodule.mul_le.mpr
  intro ab hab c hc
  refine Submodule.mul_induction_on (M := I) (N := I)
    (C := fun z => z * c ∈ (⊥ : Ideal (Box A))) hab ?_ ?_
  · intro a ha b hb
    change a.fst.fst = 0 at ha
    change b.fst.fst = 0 at hb
    change c.fst.fst = 0 at hc
    apply Ideal.mem_bot.mpr
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp [ha,hb,hc,op_smul_eq_smul]
  · intro a b ha hb
    rw [add_mul]
    exact add_mem ha hb

def test : TripleChart.Jets k A 2 →+* Box A :=
  quotientEvaluation k A (walk X Y).toRingHom (origin k A).toRingHom (RingHom.id A)
    (RingHom.ext fun z => DFunLike.congr_fun (walk_center X Y) z) (box_cube k A)

theorem start (a : A) : test X Y (pt k A 2 0 a) = path (0 : Derivation k A A) 0 a := by
  change walk X Y (a ⊗ₜ[k] (1 ⊗ₜ[k] 1)) = _
  simp [walk,threeMap_tmul]
theorem middle (a : A) : test X Y (pt k A 2 1 a) = path X 0 a := by
  change walk X Y (1 ⊗ₜ[k] (a ⊗ₜ[k] 1)) = _
  simp [walk,threeMap_tmul]
theorem finish (a : A) : test X Y (pt k A 2 2 a) = path X Y a := by
  change walk X Y (1 ⊗ₜ[k] (1 ⊗ₜ[k] a)) = _
  simp [walk,threeMap_tmul]

end
end GLCJet.Curl
