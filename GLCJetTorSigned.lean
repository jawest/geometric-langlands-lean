import GLCJetTorPlanes
import GLCJetTorAxes
import Mathlib.Algebra.Polynomial.Roots

/-! Detect coefficients on the entire Laurent zero section via all nonzero evaluations. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

attribute [local instance] laurentModule pointModule

variable (v : kˣ)

def sample : L →+* k := IsLocalization.Away.lift (x k)
    (g := subst k (RingHom.id k) (v : k) 0) (by rw [subst_x];exact v.isUnit)

omit [CharZero k] in
theorem sample_j (p : T) :
    sample k v (j p) = subst k (RingHom.id k) (v : k) 0 p :=
  IsLocalization.Away.lift_eq _ _ _

omit [CharZero k] in
theorem sample_y : sample k v (y k) = ↑(v⁻¹) := by
  have h := congrArg (sample k v) (xy k)
  rw [map_mul,sample_j,subst_x,map_one] at h
  apply v.isUnit.mul_right_inj.mp
  rw [h,Units.mul_inv]

theorem sample_common :
    (Incidence.reduce k).comp (lower k) =
      (sample k v).comp ((j).comp (north k).toRingHom) := by
  rw [common]
  apply cone_ext k
  · intro c
    change Incidence.reduce k (firstChart k (north k (algebraMap k S c))) =
      sample k v (j (north k (algebraMap k S c)))
    rw [AlgHom.commutes,AlgHom.commutes,sample_j,subst_const]
    rfl
  · change Incidence.reduce k (firstChart k (north k (eC k))) = sample k v (j (north k (eC k)))
    rw [north_e,chart_t,sample_j,subst_t]; rfl
  · change Incidence.reduce k (firstChart k (north k (fC k))) = sample k v (j (north k (fC k)))
    simp [north_f,sample_j,chart_x,subst_t]
  · change Incidence.reduce k (firstChart k (north k (hC k))) = sample k v (j (north k (hC k)))
    simp [north_h,sample_j,chart_x,subst_t]

def atPair : L →+ J k →+ k where
  toFun a :=
    { toFun := fun z => sample k v a * (lower k z.val).snd
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  map_zero' := by ext z; simp
  map_add' := by intros;ext z;simp [add_mul]

def atRead : L ⊗[S] ↥(J k) →+ k := TensorProduct.liftAddHom (atPair k v) (by
  intro a m z
  change sample k v (j (north k a) * m) * (lower k z.val).snd =
    sample k v m * (lower k (a*z.val)).snd
  rw [map_mul,map_mul,DualNumber.snd_mul,fst_zero,mul_zero,add_zero]
  have h : (lower k a).fst = sample k v (j (north k a)) :=
    DFunLike.congr_fun (sample_common k v) a
  rw [h];ring)

theorem sample_value (b : L) :
    atRead k v ((collect (J k)).lTensor L (laurentCycle k b)) = sample k v b * 2 := by
  rw [laurentCycle,map_sub,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,
      collect_basis,collect_basis,map_sub]
  change sample k v (b*2) * (lower k (fC k)).snd -
    sample k v (b * j (x k)) * (lower k (hC k)).snd = _
  rw [(lower_values k).2.1,(lower_values k).2.2,map_mul,map_ofNat]
  simp

theorem sample_descends (b c : L) (h : laurentClass k b = laurentClass k c) :
    sample k v b * 2 = sample k v c * 2 := by
  have e := (ModuleCat.mono_iff_injective (openIso k).inv).mp inferInstance h
  rw [cls,cls,Submodule.Quotient.eq] at e
  obtain ⟨w,hw⟩ := e
  change incoming (J k) L w = laurentCycle k b - laurentCycle k c at hw
  have g := kill_incoming (J k) L w
  rw [hw] at g
  have hh := congrArg (atRead k v) g
  rw [map_sub,map_sub,sample_value,sample_value,map_zero] at hh
  exact sub_eq_zero.mp hh

theorem same_samples {b c : L} (h : laurentClass k b = laurentClass k c) :
    sample k v b = sample k v c :=
  mul_right_cancel₀ (by norm_num : (2 : k) ≠ 0) (sample_descends k v b c h)

omit [CharZero k] in
theorem sample_north (p : Polynomial k) :
    sample k v (j (Polynomial.C p)) = Polynomial.eval (v : k) p := by
  rw [sample_j,subst]
  change Polynomial.eval₂ _ _ (Polynomial.C p) = _
  rw [Polynomial.eval₂_C];rfl

omit [CharZero k] in
theorem sample_south (p : Polynomial k) :
    sample k v (change k (Polynomial.C p)) = Polynomial.eval (↑(v⁻¹) : k) p := by
  have hh : (sample k v).comp (change k) =
      subst k (RingHom.id k) (↑(v⁻¹) : k) 0 := by
    apply plane_ext k
    · intro a
      rw [RingHom.comp_apply,change_c,sample_j,subst_const,subst_const]
    · rw [RingHom.comp_apply,change_x,sample_y,subst_x]
    · rw [RingHom.comp_apply,change_t,map_mul,sample_j,subst_t,mul_zero,subst_t]
  change ((sample k v).comp (change k)) _ = _
  rw [hh,subst]
  change Polynomial.eval₂ _ _ (Polynomial.C p) = _
  rw [Polynomial.eval₂_C];rfl

theorem ext_units (p q : Polynomial k)
    (h : ∀ u : kˣ, Polynomial.eval (u : k) p = Polynomial.eval (u : k) q) : p = q := by
  letI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_univ.diff (Set.finite_singleton (0 : k)))
  intro a ha
  exact h (Units.mk0 a ha.2)

end
end GLCJet.Excess

/-! The two coordinate actions have different annihilating syzygies. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.MonoidalCategory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R]

open TensorProduct
variable (I : Ideal R) {M D : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup D] [Module R D] (a : R →ₗ[R] D)

theorem via_relation (he : Function.Exact (d₁ I) a) (hs : Function.Surjective a)
    (f : M →ₗ[R] M) (z : M ⊗[R] relations I) (hz : down I M z = 0)
    (w : relations I) (hw : d₁ I w = 0) (m : M)
    (e : f.rTensor (relations I) z = m ⊗ₜ[R] w) :
    move D f ((torIso I M a he hs).inv (cls (incoming I M) (down I M) z hz)) = 0 := by
  obtain ⟨v,hv⟩ := (exact_at_one I w).mp hw
  have h : f.rTensor (relations I) z = incoming I M (m ⊗ₜ[R] v) := by
    rw [e,incoming,LinearMap.lTensor_tmul,hv]
  rw [tor_natural I a he hs f z hz _ (chain I M _) h]
  have h0 : cls (incoming I M) (down I M) _ (chain I M (m ⊗ₜ[R] v)) = 0 := by
    rw [cls,Submodule.Quotient.mk_eq_zero]
    exact ⟨m ⊗ₜ[R] v,rfl⟩
  rw [h0,map_zero]

theorem dbasis (v : I) : d₁ I (Finsupp.single v 1) = v.val := by
  rw [d₁,LinearMap.comp_apply,collect_basis];rfl

open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

attribute [local instance] pointModule
section
attribute [local instance] reciprocalModule southAction

theorem south_kill : t k • reciprocalClass k = 0 := by
  let F := Finsupp.single (fRel k) (1 : S)
  let H := Finsupp.single (hRel k) (1 : S)
  apply via_relation (J k) (aug k) (aug_exact k) (aug_onto k)
    (mult (south k).toRingHom (t k)) _ (reciprocal_zero k)
    (hC k • F - fC k • H) _ (1 : T)
  · rw [reciprocalCycle,map_sub,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,tmul_sub,
      tmul_smul,tmul_smul]
    change (t k * (x k * 2)) ⊗ₜ[S] F - (t k * 1) ⊗ₜ[S] H =
      (south k (hC k) * 1) ⊗ₜ[S] F - (south k (fC k) * 1) ⊗ₜ[S] H
    rw [south_f,south_h,show t k * (x k * 2) = 2 * x k * t k * 1 by ring]
  · dsimp [F,H]
    rw [map_sub,map_smul,map_smul,dbasis,dbasis]
    exact sub_eq_zero.mpr (mul_comm _ _)
end

section
attribute [local instance] chartModule northAction

theorem north_double : ((2 : T) * t k) • signedClass k = 0 := by
  let F := Finsupp.single (fRel k) (1 : S)
  let H := Finsupp.single (hRel k) (1 : S)
  apply via_relation (J k) (aug k) (aug_exact k) (aug_onto k)
    (mult (north k).toRingHom (2 * t k)) _ (cycle k)
    ((4 * eC k) • F - (-hC k) • H) _ (1 : T)
  · rw [first,second,map_sub,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,tmul_sub,
      tmul_smul,tmul_smul]
    change (2 * t k * 2) ⊗ₜ[S] F - (2 * t k * x k) ⊗ₜ[S] H =
      (north k (4 * eC k) * 1) ⊗ₜ[S] F - (north k (-hC k) * 1) ⊗ₜ[S] H
    rw [map_mul,map_ofNat,north_e,map_neg,north_h,
      show 2 * t k * 2 = 4 * t k * 1 by ring,
      show 2 * t k * x k = -(-2 * x k * t k) * 1 by ring]
  · dsimp [F,H]
    rw [map_sub,map_smul,map_smul,dbasis,dbasis]
    change 4 * eC k * fC k - -hC k * hC k = 0
    calc
      _ = hC k ^ 2 + 4 * fC k * eC k := by ring
      _ = 0 := equation k

theorem north_kill : t k • signedClass k = 0 := by
  have h : IsUnit (2 : T) := by
    simpa using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map (algebraMap k T)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp h
  have e := congrArg (fun w : affineTor k => u • w) (north_double k)
  dsimp only at e
  rw [← mul_smul,← mul_assoc,hu,one_mul,smul_zero] at e
  exact e
end
end
end GLCJet.Excess

/-! The cyclic Tor submodules are free of rank one over the reduced affine charts. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

section
attribute [local instance] northAction

theorem north_inj :
    Function.Injective (fun p : Polynomial k => Polynomial.C p • signedClass k) := by
  intro p q h
  have e := congrArg (northRestrict k) h
  dsimp only at e
  rw [north_times,north_times] at e
  apply ext_units k
  intro v
  have g := same_samples k v e
  rwa [sample_north,sample_north] at g

theorem north_ann (p : T) : p • signedClass k = 0 ↔ t k ∣ p :=
  axis_ker _ (north_kill k) (north_inj k) p

def northFrame :
    letI : Module (Polynomial k) ↥(northSpan k) := axisAction (A := Polynomial k) (signedClass k)
    Polynomial k ≃ₗ[Polynomial k] ↥(northSpan k) :=
  axisEquiv _ (north_kill k) (north_inj k)

end

section
attribute [local instance] southAction

theorem south_inj :
    Function.Injective (fun p : Polynomial k => Polynomial.C p • reciprocalClass k) := by
  intro p q h
  have e := congrArg (southRestrict k) h
  dsimp only at e
  rw [south_times,south_times] at e
  apply ext_units k
  intro v
  have g := same_samples k (v⁻¹) e
  rw [map_mul,map_mul,sample_south,sample_south,sample_y,inv_inv] at g
  exact mul_right_cancel₀ v.ne_zero g

def southFrame :
    letI : Module (Polynomial k) ↥(southSpan k) := axisAction (A := Polynomial k) (reciprocalClass k)
    Polynomial k ≃ₗ[Polynomial k] ↥(southSpan k) :=
  axisEquiv _ (south_kill k) (south_inj k)

end
end
end GLCJet.Excess

/-! The images of the two frames generate the same cyclic module on the
actual Laurent overlap. Its coefficient kernel is the ideal of the zero section. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

attribute [local instance] pointModule laurentModule northAction southAction

def openAction : Module L (laurentTor k) :=
  scalar ((j).comp (north k).toRingHom) D
attribute [local instance] openAction

theorem frame_forward : j (x k) • southOnOpen k = northOnOpen k :=
  transition k

theorem frame_backward : y k • northOnOpen k = southOnOpen k :=
  transition_inv k

theorem north_open_mul (p : T) :
    j p • northOnOpen k = northRestrict k (p • signedClass k) := by
  change move D (times k (j p)) (northOnOpen k) = _
  unfold northOnOpen
  rw [north_image,times_image,mul_one,north_times]

theorem south_open_mul (p : T) :
    change k p • southOnOpen k = southRestrict k (p • reciprocalClass k) := by
  change move D (times k (change k p)) (southOnOpen k) = _
  rw [south_image,times_image,south_times]

theorem open_kernel (p : T) : j p • northOnOpen k = 0 ↔ t k ∣ p := by
  rw [north_open_mul]
  constructor
  · intro h
    rw [axis_reduce _ (north_kill k) p,north_times] at h
    have hz := north_times k (Polynomial.C 0)
    rw [map_zero,zero_smul,map_zero] at hz
    have g := h.trans hz
    have e : p.coeff 0 = 0 := by
      apply ext_units k
      intro v
      have u := same_samples k v g
      rw [sample_north,map_zero,map_zero] at u
      rw [u,Polynomial.eval_zero]
    exact Polynomial.X_dvd_iff.mpr e
  · intro h
    rw [(north_ann k p).mpr h,map_zero]

theorem open_ann (b : L) :
    b • northOnOpen k = 0 ↔ j (t k) ∣ b := by
  constructor
  · intro h
    obtain ⟨n,p,e⟩ := IsLocalization.Away.surj (x k) b
    have hp : t k ∣ p := by
      apply (open_kernel k p).mp
      rw [← e,mul_comm,mul_smul,h,smul_zero]
    have hn : b = j p * y k ^ n := by
      rw [← e,mul_assoc,← mul_pow,xy,one_pow,mul_one]
    rw [hn]
    exact dvd_mul_of_dvd_left (map_dvd j hp) _
  · rintro ⟨q,rfl⟩
    rw [mul_comm,mul_smul,(open_kernel k (t k)).mpr dvd_rfl,smul_zero]

theorem south_open_ann (b : L) :
    b • southOnOpen k = 0 ↔ j (t k) ∣ b := by
  rw [← open_ann]
  constructor
  · intro h
    rw [← frame_forward,← mul_smul,mul_comm,mul_smul,h,smul_zero]
  · intro h
    rw [← frame_backward,← mul_smul,mul_comm,mul_smul,h,smul_zero]

end
end GLCJet.Excess
