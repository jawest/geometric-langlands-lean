import GLCJetSymTransport

/-! On the regular line the transport sends 1 to 1 at every order.
Thus the tensor unit has the canonical reidentification of the two
endpoint scalar modules. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 160
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable {U : Atlas k R s A}
open LocalChart Law Glue Unframe CategoryTheory.MonoidalCategory
attribute [local instance] Glue.pullModule

section
variable {J : Type} [CommRing J] (p q : R →+* J)

def eval : Pull p R ≃ₗ[J] J :=
  letI := p.toAlgebra
  AlgebraTensorModule.rid R J J

theorem eval_one : eval p (gen p (1:R)) = 1 := by
  letI := p.toAlgebra
  change AlgebraTensorModule.rid R J J ((1:J) ⊗ₜ[R] (1:R)) = 1
  rw [AlgebraTensorModule.rid_tmul,one_smul]

def scalar : Pull p R ≃ₗ[J] Pull q R := (eval p).trans (eval q).symm

theorem scalar_gen : scalar p q (gen p (1:R)) = gen q (1:R) := by
  rw [scalar,LinearEquiv.trans_apply,eval_one,← eval_one q,LinearEquiv.symm_apply_apply]

theorem scalar_ext {f g : Pull p R ≃ₗ[J] Pull q R}
    (h : f (gen p (1:R)) = g (gen p (1:R))) : f = g := by
  apply LinearEquiv.ext
  intro z
  induction z using generate p with
  | hz => simp
  | ha _ _ a b => rw [map_add,map_add,a,b]
  | hs _ _ a => rw [map_smul,map_smul,a]
  | hg a =>
    have e : gen p a = p a • gen p (1:R) := by
      rw [← Reverse.gen_scalar,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,h]

theorem scalar_extend {W : Type} [CommRing W] {a b : R →+* W} (φ : J →+* W)
    (hp : ∀ x, φ (p x) = a x) (hq : ∀ x, φ (q x) = b x) :
    extend φ hp hq (scalar p q) (gen a (1:R)) = gen b (1:R) := by
  rw [extend_gen,scalar_gen,send_gen]
end

def canonical (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : System k R R where
  iso n := scalar (right k R n).toRingHom (left k R n).toRingHom
  normal n := by
    unfold Normalized
    apply scalar_ext
    rw [scalar_extend]
    rfl
  cut h := by
    unfold reduceJet
    apply scalar_ext
    rw [scalar_extend,scalar_gen]
  law n := by
    unfold Cocycle Unframe.along
    apply scalar_ext
    rw [LinearEquiv.trans_apply,scalar_extend,scalar_extend,scalar_extend]

theorem scalar_system (U : Atlas k R s A) :
    (𝟙_ (JetsObj U)).system = canonical k R := by
  let F := cover U (line U).base
  change build F (line U).op = canonical k R
  apply extract_injective F
  rw [extract_build]
  apply flat_ext
  apply AddMonoidHom.ext
  intro a
  have eq : (extract F (canonical k R)).op (1:R) = 0 := by
    change Reverse.peel k R R (scalar _ _ (gen _ (1:R))) = 0
    rw [scalar_gen,Reverse.peel_gen]
  have h := (extract F (canonical k R)).rule a (1:R)
  erw [eq,smul_zero,zero_add,smul_eq_mul,mul_one] at h
  exact h.symm

theorem scalar_normalization (U : Atlas k R s A) (n : ℕ) :
    (𝟙_ (JetsObj U)).system.iso n (gen (right k R n).toRingHom (1:R)) =
      gen (left k R n).toRingHom (1:R) := by
  rw [scalar_system]
  exact scalar_gen _ _

end
end GLCJet.Tower.Sym
