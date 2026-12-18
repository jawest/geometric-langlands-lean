import GLCSpectralCoefficientModel
import GLCSpectralFreeDual

/-! # Two polynomial summands for the free target, with differential minus X -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

open scoped Polynomial
variable (k : Type u) [Field k]

def pairRead : (k[X] × k[X]) →ₗ[k] Seq (regular k) where
  toFun a n := ⟨a.1.coeff n,a.2.coeff n⟩
  map_add' := by intros; funext; apply TrivSqZeroExt.ext <;> simp
  map_smul' := by intros; funext; apply TrivSqZeroExt.ext <;> simp [Polynomial.coeff_smul]

theorem pair_fst (x : k[X] × k[X]) (n : ℕ) : (pairRead k x n).fst = x.1.coeff n := rfl
theorem pair_snd (x : k[X] × k[X]) (n : ℕ) : (pairRead k x n).snd = x.2.coeff n := rfl

def pairD (R : Type u) [CommRing R] (a : R) : Module.End R (R × R) where
  toFun x := (0,-(a*x.1))
  map_add' x y := by simp [mul_add, add_comm]
  map_smul' b x := by simp [mul_left_comm a b]

def freeModel : Model (hom (regular k)) (k[X] × k[X]) where
  read := pairRead k
  inj := fun x y h => Prod.ext (Polynomial.ext fun n => congrArg TrivSqZeroExt.fst (congrFun h n))
    (Polynomial.ext fun n => congrArg TrivSqZeroExt.snd (congrFun h n))
  full j y h := by
    obtain ⟨p,hp⟩ := finite_coeff (k := k) (fun n => (y n).fst) (j.toNat+1)
      (fun n hn => (row_iff.mp h n).1 (by omega))
    obtain ⟨q,hq⟩ := finite_coeff (k := k) (fun n => (y n).snd) (j.toNat+1)
      (fun n hn => (row_iff.mp h n).2 (by omega))
    exact ⟨(p,q),funext fun n => TrivSqZeroExt.ext (hp n) (hq n)⟩
  d := (pairD k[X] Polynomial.X).restrictScalars k
  t := (Polynomial.X : k[X]) • (LinearMap.id : Module.End k (k[X] × k[X]))
  chain x := by
    funext n
    change pairRead k (0,-(Polynomial.X*x.1)) n = boundary (regular k) (pairRead k x) n
    cases n with
    | zero => rw [free_zero]; apply TrivSqZeroExt.ext <;> simp [pair_fst,pair_snd]
    | succ n =>
      rw [free_succ]
      apply TrivSqZeroExt.ext <;> simp [pair_fst,pair_snd,Polynomial.coeff_X_mul]
  variableMap x := by
    funext n
    change pairRead k (Polynomial.X*x.1,Polynomial.X*x.2) n = advance (regular k) (pairRead k x) n
    cases n with
    | zero => rw [advance_zero]; apply TrivSqZeroExt.ext <;> simp [pair_fst,pair_snd]
    | succ n => rw [advance_succ]; apply TrivSqZeroExt.ext <;> simp [pair_fst,pair_snd,
        Polynomial.coeff_X_mul]

theorem free_iso : IsIso (induced (expansion (freeModel k))) := expansion_iso _

theorem pair_action (p : k[X]) (v : k[X] × k[X]) :
    action (model (freeModel k)) p v = p • v :=
  multiplication_action _ (fun _ => rfl) p v

theorem free_gr (x : k[X] × k[X]) :
    x ∈ (model (freeModel k)).gr i ↔
      ∀ n : ℕ, (i ≠ 2*n → x.1.coeff n = 0) ∧ (i ≠ 2*n-1 → x.2.coeff n = 0) := by
  change pairRead k x ∈ rows (regular k) i ↔ _
  rw [row_iff]
  apply forall_congr'
  intro n
  change ((-2*(n:ℤ)+i ≠ 0 → x.1.coeff n = 0) ∧
    (-2*(n:ℤ)+i ≠ -1 → x.2.coeff n = 0)) ↔ _
  exact and_congr (imp_congr (by omega) Iff.rfl) (imp_congr (by omega) Iff.rfl)

end
end GLCSpectral.Koszul
