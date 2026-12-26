import GLCJetTorQuadratic

/-! Laurent representatives of the two additional classes. The north formula
retains the correction in the original signed direction before taking Tor. -/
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
attribute [local instance] laurentModule pointModule openAction

def openQuadCycle (b : L) : L ⊗[S] relations (J k) :=
  b ⊗ₜ[S] Finsupp.single (squareRel k) 1 +
    (b * y k ^ 2 * j (t k)) ⊗ₜ[S] Finsupp.single (fRel k) 1

theorem openQuad_zero (b : L) : down (J k) L (openQuadCycle k b) = 0 := by
  rw [openQuadCycle,map_add,down_basis,down_basis]
  change j (north k (eC k ^ 2)) * b +
    j (north k (fC k)) * (b * y k ^ 2 * j (t k)) = 0
  rw [map_pow,north_e,north_f,map_pow,map_mul,map_neg,map_pow]
  calc
    _ = (1 - (j (x k) * y k)^2) * j (t k)^2 * b := by ring
    _ = 0 := by rw [xy];ring

def openQuad (b : L) : laurentTor k :=
  (openIso k).inv (cls (incoming (J k) L) (down (J k) L) (openQuadCycle k b)
    (openQuad_zero k b))

theorem scale_quad (a b : L) : a • openQuad k b = openQuad k (a*b) := by
  apply tor_natural (J k) (aug k) (aug_exact k) (aug_onto k) (times k a)
    _ (openQuad_zero k b) _ (openQuad_zero k (a*b))
  rw [openQuadCycle,openQuadCycle,map_add,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul]
  simp only [times,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]

def southQuadratic := southRestrict k (southExtra k)
def northQuadratic := northRestrict k (northExtra k)

section
attribute [local instance] reciprocalModule

theorem south_quad_image : southQuadratic k = openQuad k 1 := by
  apply tor_natural (J k) (aug k) (aug_exact k) (aug_onto k) (localizeSouth k)
    _ (southExtra_zero k) _ (openQuad_zero k 1)
  rw [southExtraCycle,map_sub,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,openQuadCycle]
  change change k 1 ⊗ₜ[S] _ - change k (x k ^ 4 * t k) ⊗ₜ[S] _ = _
  have h : y k ^ 4 * (-(j (x k))^2 * j (t k)) = -(y k ^ 2 * j (t k)) := by
    calc
      _ = -(y k ^ 2 * j (t k)) * (j (x k) * y k)^2 := by ring
      _ = _ := by rw [xy];ring
  rw [map_one,map_mul,map_pow,change_x,change_t,h,one_mul,neg_tmul,sub_neg_eq_add]
end

section
attribute [local instance] chartModule

theorem north_quad_chain :
    (localizeNorth k).rTensor (relations (J k)) (northExtraCycle k) =
      openQuadCycle k (2 * j (x k)) - laurentCycle k (j (t k) * y k) := by
  rw [northExtraCycle,map_add,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
    openQuadCycle,laurentCycle]
  change j (t k) ⊗ₜ[S] _ + j (2 * x k) ⊗ₜ[S] _ = _
  have e : 2 * j (x k) * y k ^ 2 * j (t k) = j (t k) * y k * 2 := by
    calc
      _ = j (t k) * y k * 2 * (j (x k) * y k) := by ring
      _ = _ := by rw [xy,mul_one]
  rw [map_mul,map_ofNat,e,mul_assoc (j (t k)) (y k) (j (x k)),mul_comm (y k) (j (x k)),xy,mul_one]
  rw [sub_sub_eq_add_sub,add_right_comm,add_sub_cancel_right,add_comm]
end
end
end GLCJet.Excess

/-! A quadratic detector on the localized resolution. Testing all units detects
exactly divisibility by the vertical coordinate, even for fractions. -/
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
attribute [local instance] laurentModule pointModule openAction

variable (v : kˣ)

omit [CharZero k] in
theorem sample_axis (p : T) :
    sample k v (j p) = Polynomial.eval (v:k) (Polynomial.eval 0 p) := by
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_sub_C (p := p)
  rw [sub_eq_iff_eq_add.mp hq,map_add,map_mul,map_add,map_mul,
    sample_north,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C]
  change sample k v (j (t k)) * _ + _ = _
  rw [sample_j,subst_t,zero_mul,zero_add,zero_mul,zero_add]

theorem samples_vanish (b : L) (h : ∀ u : kˣ, sample k u b = 0) : j (t k) ∣ b := by
  obtain ⟨n,p,e⟩ := IsLocalization.Away.surj (x k) b
  have hp : t k ∣ p := by
    apply Polynomial.X_dvd_iff.mpr
    apply ext_units k
    intro u
    have g := sample_axis k u p
    rw [← e,map_mul,h,zero_mul] at g
    rw [Polynomial.coeff_zero_eq_eval_zero,← g,Polynomial.eval_zero]
  have hn : b = j p * y k ^ n := by
    rw [← e,mul_assoc,← mul_pow,xy,one_pow,mul_one]
  rw [hn]
  exact dvd_mul_of_dvd_left (map_dvd j hp) _

def squarePair : L →+ J k →+ k where
  toFun a :=
    { toFun := fun z => sample k v a * (eAxis k z.val).coeff 2
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  map_zero' := by ext z; simp
  map_add' := by intros;ext z;simp [add_mul]

def squareRead : L ⊗[S] ↥(J k) →+ k := TensorProduct.liftAddHom (squarePair k v) (by
  intro a m z
  change sample k v (j (north k a) * m) * (eAxis k z.val).coeff 2 =
    sample k v m * (eAxis k (a*z.val)).coeff 2
  have h : Polynomial.eval 0 (north k a) = Polynomial.C ((eAxis k a).coeff 0) :=
    chart_axis k false a
  rw [map_mul,sample_axis,h,Polynomial.eval_C,square_smul]
  ring)

theorem square_basis (b : L) (r : J k) :
    squareRead k v ((collect (J k)).lTensor L (b ⊗ₜ[S] Finsupp.single r 1)) =
      sample k v b * (eAxis k r.val).coeff 2 := by
  rw [LinearMap.lTensor_tmul,collect_basis]
  rfl

theorem quadratic_separates {b c : L} (h : openQuad k b = laurentClass k c) :
    j (t k) ∣ b := by
  have e := (ModuleCat.mono_iff_injective (openIso k).inv).mp inferInstance h
  rw [cls,cls,Submodule.Quotient.eq] at e
  obtain ⟨w,hw⟩ := e
  change incoming (J k) L w = openQuadCycle k b - laurentCycle k c at hw
  have g := kill_incoming (J k) L w
  rw [hw] at g
  apply samples_vanish k
  intro u
  have hh := congrArg (squareRead k u) g
  obtain ⟨a₀,b₀,c₁⟩ := quad_values k
  simpa only [openQuadCycle,laurentCycle,map_sub,map_add,map_zero,square_basis,
    a₀,b₀,c₁,mul_one,mul_zero,add_zero,sub_zero] using hh

end
end GLCJet.Excess

/-! The correction dies in actual Tor. The two quadratic classes differ by 2X. -/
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
attribute [local instance] laurentModule pointModule openAction

theorem correction_zero : laurentClass k (j (t k) * y k) = 0 := by
  have h := (south_open_ann k (j (t k))).mpr dvd_rfl
  rw [south_image] at h
  change move D (times k (j (t k))) (laurentClass k (y k)) = 0 at h
  rwa [times_image] at h

section
attribute [local instance] chartModule

theorem north_quad_image : northQuadratic k = openQuad k (2 * j (x k)) := by
  let w := openQuadCycle k (2 * j (x k)) - laurentCycle k (j (t k) * y k)
  have hw : down (J k) L w = 0 := by
    dsimp only [w]
    rw [map_sub,openQuad_zero,laurent_zero,sub_zero]
  calc
    northQuadratic k =
        (openIso k).inv (cls (incoming (J k) L) (down (J k) L) w hw) :=
      tor_natural (J k) (aug k) (aug_exact k) (aug_onto k) (localizeNorth k)
        _ (northExtra_zero k) _ hw (north_quad_chain k)
    _ = openQuad k (2 * j (x k)) - laurentClass k (j (t k) * y k) := by
      unfold openQuad laurentClass
      rw [← map_sub]
      rfl
    _ = _ := by rw [correction_zero,sub_zero]
end

theorem quad_forward : (2 * j (x k)) • southQuadratic k = northQuadratic k := by
  rw [south_quad_image,scale_quad,mul_one,north_quad_image]

def halfUnit : L := j (algebraMap k T ((2:k)⁻¹))

theorem half_two : halfUnit k * 2 = 1 := by
  let φ := (j).comp (algebraMap k T)
  have h := congrArg φ (inv_mul_cancel₀ (by norm_num : (2:k) ≠ 0))
  rw [map_mul,map_ofNat,map_one] at h
  exact h

theorem inverse_factor : (halfUnit k * y k) * (2 * j (x k)) = 1 := by
  calc
    _ = (halfUnit k * 2) * (j (x k) * y k) := by ring
    _ = _ := by rw [half_two,xy,mul_one]

theorem quad_backward : (halfUnit k * y k) • northQuadratic k = southQuadratic k := by
  rw [← quad_forward,← mul_smul,inverse_factor,one_smul]

end
end GLCJet.Excess

/-! The two-column transition and its inverse act on all Laurent coefficients. -/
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
attribute [local instance] laurentModule pointModule openAction

def northColumns (p : L × L) : laurentTor k :=
  p.1 • northOnOpen k + p.2 • northQuadratic k

def southColumns (p : L × L) : laurentTor k :=
  p.1 • southOnOpen k + p.2 • southQuadratic k

/-- Coefficients of a north combination expressed in the south frame. -/
def transitionPair : (L × L) ≃ₗ[L] (L × L) where
  toFun p := (p.1 * j (x k),p.2 * (2 * j (x k)))
  invFun p := (p.1 * y k,p.2 * (halfUnit k * y k))
  left_inv p := by
    have e := (mul_comm _ _).trans (inverse_factor k)
    simp only [mul_assoc p.1,mul_assoc p.2,xy,e,mul_one]
  right_inv p := by
    have e := (mul_comm _ _).trans (xy k)
    simp only [mul_assoc p.1,mul_assoc p.2,e,inverse_factor,mul_one]
  map_add' p q := by simp [add_mul]
  map_smul' c p := by simp [mul_assoc]

theorem matrix_forward (p : L × L) :
    southColumns k (transitionPair k p) = northColumns k p := by
  change (p.1 * j (x k)) • southOnOpen k + (p.2 * (2 * j (x k))) • southQuadratic k = _
  rw [mul_smul,mul_smul,frame_forward,quad_forward]
  rfl

theorem matrix_backward (p : L × L) :
    northColumns k ((transitionPair k).symm p) = southColumns k p := by
  rw [← matrix_forward,LinearEquiv.apply_symm_apply]

theorem common_plane :
    Submodule.span L {northOnOpen k,northQuadratic k} =
      Submodule.span L {southOnOpen k,southQuadratic k} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · rw [← frame_forward]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [← quad_forward]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · rw [← frame_backward]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [← quad_backward]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem off_diagonal (a : L) :
    northQuadratic k = (2 * j (x k)) • southQuadratic k + a • southOnOpen k ↔
      j (t k) ∣ a := by
  rw [quad_forward,← south_open_ann,eq_comm,add_eq_left]

end
end GLCJet.Excess

/-! Exact joint kernel. Independence is over the reduced Laurent axis. -/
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
attribute [local instance] laurentModule pointModule openAction

section
attribute [local instance] chartModule northAction

theorem north_quad_scale (p : T) :
    northRestrict k (p • northExtra k) = j p • northQuadratic k := by
  have e : (localizeNorth k).comp (mult (north k).toRingHom p) =
      (times k (j p)).comp (localizeNorth k) := LinearMap.ext (fun a => map_mul j p a)
  change (move D (mult (north k).toRingHom p) ≫ move D (localizeNorth k)) (northExtra k) = _
  rw [← move_comp,e,move_comp,ModuleCat.comp_apply]
  rfl

theorem north_quad_kill : j (t k) • northQuadratic k = 0 := by
  rw [← north_quad_scale,northExtra_kill,map_zero]
end

theorem south_quad_kill : j (t k) • southQuadratic k = 0 := by
  rw [← quad_backward,← mul_smul,mul_comm,mul_smul,north_quad_kill,smul_zero]

theorem south_kernel (a b : L) :
    southColumns k (a,b) = 0 ↔ j (t k) ∣ a ∧ j (t k) ∣ b := by
  have vanish (hb : j (t k) ∣ b) : b • southQuadratic k = 0 := by
    obtain ⟨c,rfl⟩ := hb
    rw [mul_comm,mul_smul,south_quad_kill,smul_zero]
  change a • southOnOpen k + b • southQuadratic k = 0 ↔ _
  constructor
  · intro h
    have e : b • southQuadratic k = (-a) • southOnOpen k := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    have hb : j (t k) ∣ b := by
      rw [south_quad_image,scale_quad,mul_one] at e
      change openQuad k b = move D (times k (-a)) (southOnOpen k) at e
      rw [south_image,times_image] at e
      exact quadratic_separates k e
    rw [vanish hb,add_zero] at h
    exact ⟨(south_open_ann k a).mp h,hb⟩
  · rintro ⟨ha,hb⟩
    rw [vanish hb,add_zero,(south_open_ann k a).mpr ha]

theorem north_kernel (a b : L) :
    northColumns k (a,b) = 0 ↔ j (t k) ∣ a ∧ j (t k) ∣ b := by
  rw [← matrix_forward]
  change southColumns k (a * j (x k),b * (2 * j (x k))) = 0 ↔ _
  rw [south_kernel]
  constructor
  · rintro ⟨ha,hb⟩
    have f := dvd_mul_of_dvd_left ha (y k)
    have g := dvd_mul_of_dvd_left hb (halfUnit k * y k)
    rw [mul_assoc,xy,mul_one] at f
    rw [mul_assoc,mul_comm (2 * j (x k)),inverse_factor,mul_one] at g
    exact ⟨f,g⟩
  · rintro ⟨ha,hb⟩
    exact ⟨dvd_mul_of_dvd_left ha _,dvd_mul_of_dvd_left hb _⟩

theorem south_survives : southOnOpen k ≠ 0 := by
  intro h
  have e := (south_open_ann k 1).mp (by rw [one_smul,h])
  have d := (open_kernel k 1).mp (by
    rw [map_one,open_ann]
    exact e)
  rw [t,Polynomial.X_dvd_iff,Polynomial.coeff_one_zero] at d
  exact one_ne_zero d

theorem wrong_shear :
    northQuadratic k ≠ (2 * j (x k)) • southQuadratic k + southOnOpen k ∧
    northQuadratic k ≠ (2 * j (x k)) • southQuadratic k - southOnOpen k := by
  rw [quad_forward]
  constructor
  · intro h
    exact south_survives k (add_eq_left.mp h.symm)
  · intro h
    exact south_survives k (sub_eq_self.mp h.symm)

theorem quadratic_survives : southQuadratic k ≠ 0 ∧ northQuadratic k ≠ 0 := by
  have z : ¬ j (t k) ∣ (1 : L) := by
    rw [← south_open_ann,one_smul]
    exact south_survives k
  constructor
  · intro h
    exact z ((south_kernel k 0 1).mp (by simp [southColumns,h])).2
  · intro h
    exact z ((north_kernel k 0 1).mp (by simp [northColumns,h])).2

end
end GLCJet.Excess
