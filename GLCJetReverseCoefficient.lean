import GLCJetReverseTensor
import GLCJetLawIdentity

/-! First-order coefficient of an endpoint tensor. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Reverse
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

section
variable {R B W M : Type} [CommRing R] [CommRing B] [AddCommGroup W] [Module R W]
  [AddCommGroup M] [Module R M] (p : R →+* B) (π : B →+ W)
  (h : ∀ a z, π (p a * z) = a • π z)

def extract (h : ∀ a z, π (p a * z) = a • π z) : Pull p M →+ (W ⊗[R] M) :=
  letI := p.toAlgebra
  let l : B →ₗ[R] W := {π with map_smul' := h}
  (l.rTensor M).toAddMonoidHom

theorem extract_pure (b : B) (x : M) : extract p π h (b • gen p x) = π b ⊗ₜ[R] x := by
  letI := p.toAlgebra
  rw [gen,smul_tmul',smul_eq_mul,mul_one]
  rfl

def insert (j : W →+ B) (hj : ∀ a w, j (a • w) = p a * j w) :
    (W ⊗[R] M) →+ Pull p M :=
  letI := p.toAlgebra
  let l : W →ₗ[R] B := {j with map_smul' := hj}
  (l.rTensor M).toAddMonoidHom

theorem insert_pure (j : W →+ B) (hj : ∀ a w, j (a • w) = p a * j w)
    (w : W) (x : M) : insert p j hj (w ⊗ₜ[R] x) = j w • gen p x := by
  letI := p.toAlgebra
  rw [gen,smul_tmul',smul_eq_mul,mul_one]
  rfl
end

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
local notation "L" => AlgHom.toRingHom (left k R 1)
local notation "P" => AlgHom.toRingHom (right k R 1)
local notation "J" => Jets k R 1
local notation "inc" => Diagonal.cotangentInclusion k R
local notation "W" => Ω[R⁄k]

theorem inc_inj : Function.Injective (Diagonal.cotangentInclusion k R) := by
  intro x y h
  exact (KaehlerDifferential.ideal k R).cotangentEquivIdeal.injective (Subtype.ext h)

theorem coefficient_exists (z : J) : ∃ w, inc w = z - L (aug k R 1 z) := by
  obtain ⟨t,ht⟩ := (Diagonal.splitHom_bijective k R).2 z
  have a : aug k R 1 z = t.fst := by
    rw [← ht]
    exact Diagonal.splitHom_aug k R t
  refine ⟨t.snd,?_⟩
  rw [a,← ht]
  change inc t.snd = L t.fst + inc t.snd - L t.fst
  abel

def coeff : J →+ W where
  toFun z := (coefficient_exists k R z).choose
  map_zero' := by
    apply inc_inj k R
    rw [(coefficient_exists k R 0).choose_spec,map_zero,map_zero,map_zero,sub_zero]
  map_add' x y := by
    apply inc_inj k R
    rw [(coefficient_exists k R _).choose_spec,map_add inc,
      (coefficient_exists k R _).choose_spec,(coefficient_exists k R _).choose_spec,map_add,map_add]
    abel

theorem inc_coeff (z : J) : inc (coeff k R z) = z - L (aug k R 1 z) :=
  (coefficient_exists k R z).choose_spec

theorem coeff_left (a : R) (z : J) : coeff k R (L a * z) = a • coeff k R z := by
  apply inc_inj k R
  rw [inc_coeff,Diagonal.cotangent_left,inc_coeff,map_mul,
    show aug k R 1 (L a) = a from aug_left k R 1 a,map_mul,mul_sub]
  rfl

theorem coeff_right (a : R) (z : J) :
    coeff k R (P a * z) = a • coeff k R z + aug k R 1 z • D k R a := by
  apply inc_inj k R
  have e : P a = inc (D k R a) + L a := sub_eq_iff_eq_add.mp (Diagonal.right_sub_left k R a)
  have c : inc (D k R a) * z = L (aug k R 1 z) * inc (D k R a) := by
    have t := Diagonal.cotangent_mul k R (D k R a) (coeff k R z)
    rw [inc_coeff,mul_sub,sub_eq_zero,mul_comm _ (L _)] at t
    exact t
  rw [inc_coeff,map_add,Diagonal.cotangent_left,Diagonal.cotangent_left,inc_coeff,map_mul,
    show aug k R 1 (P a) = a from aug_right k R 1 a,map_mul,e,add_mul,c]
  change L _ * inc _ + L a * z - L a * L _ = L a * _ + L _ * inc _
  rw [mul_sub]
  abel

theorem coeff_inc (ω : W) : coeff k R (inc ω) = ω := by
  apply inc_inj k R
  rw [inc_coeff,show aug k R 1 (inc ω) = 0 from Diagonal.cotangent_aug k R ω,map_zero,sub_zero]

def peel (M : Type) [AddCommGroup M] [Module R M] : Pull L M →+ (W ⊗[R] M) :=
  extract L (coeff k R) (coeff_left k R)

def pack (M : Type) [AddCommGroup M] [Module R M] : (W ⊗[R] M) →+ Pull L M :=
  insert L (inc).toAddMonoidHom (Diagonal.cotangent_left k R)

theorem pack_pure (ω : W) (x : M) : pack k R M (ω ⊗ₜ[R] x) = inc ω • gen L x :=
  insert_pure L (inc).toAddMonoidHom (Diagonal.cotangent_left k R) ω x

theorem peel_pure (z : J) (x : M) : peel k R M (z • gen L x) = coeff k R z ⊗ₜ[R] x :=
  extract_pure L (coeff k R) (coeff_left k R) z x

theorem peel_pack (z : W ⊗[R] M) : peel k R M (pack k R M z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul ω x => rw [pack_pure,peel_pure,coeff_inc]

theorem peel_gen (x : M) : peel k R M (gen L x) = 0 := by
  have h : coeff k R 1 = 0 := by
    apply inc_inj k R
    rw [inc_coeff,map_one,map_one,map_zero,sub_self]
  simpa only [one_smul,h,zero_tmul] using peel_pure k R 1 x

end
end GLCJet.Reverse
