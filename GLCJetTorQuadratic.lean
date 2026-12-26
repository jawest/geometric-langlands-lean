import GLCJetTorSigned

/-! Detect the relation e² independently of f and h, by restriction to the e-axis. -/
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

local notation "P" => Polynomial k

def squareRel : J k := ⟨eC k ^ 2, by
  change Infiber.upperPoint k (eC k ^ 2) = 0
  rw [map_pow,(Upper.upper_coords k).1,pow_two,eps_mul_eps]⟩

def eAxis : S →+* P :=
  (subst k Polynomial.C 0 Polynomial.X).comp (north k).toRingHom

theorem axis_e : eAxis k (eC k) = Polynomial.X := by
  change subst k _ _ _ (north k (eC k)) = _
  rw [north_e,subst_t]

theorem axis_f : eAxis k (fC k) = 0 := by
  change subst k _ _ _ (north k (fC k)) = _
  simp [north_f,subst_x]

theorem axis_h : eAxis k (hC k) = 0 := by
  change subst k _ _ _ (north k (hC k)) = _
  simp [north_h,subst_x]

theorem jet_axis :
    (Polynomial.aeval (ε : D)).toRingHom.comp (eAxis k) = (Infiber.upperPoint k).toRingHom := by
  apply cone_ext k
  · intro c
    change Polynomial.aeval (ε : D) (subst k Polynomial.C 0 Polynomial.X
      (north k (algebraMap k S c))) = Infiber.upperPoint k (algebraMap k S c)
    rw [AlgHom.commutes,subst_const,Polynomial.aeval_C,AlgHom.commutes]
  · change Polynomial.aeval (ε : D) (eAxis k (eC k)) = Infiber.upperPoint k (eC k)
    rw [axis_e,Polynomial.aeval_X,(Upper.upper_coords k).1]
  · change Polynomial.aeval (ε : D) (eAxis k (fC k)) = Infiber.upperPoint k (fC k)
    rw [axis_f,map_zero,(Upper.upper_coords k).2.1]
  · change Polynomial.aeval (ε : D) (eAxis k (hC k)) = Infiber.upperPoint k (hC k)
    rw [axis_h,map_zero,(Upper.upper_coords k).2.2]

omit [CharZero k] in
theorem epsTrunc (p : P) (hp : Polynomial.aeval (ε : D) p = 0) :
    ∃ q : P, p = Polynomial.X * (Polynomial.X * q) := by
  obtain ⟨a,ha⟩ := Polynomial.X_dvd_sub_C (p := p)
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_sub_C (p := a)
  have e := sub_eq_iff_eq_add.mp ha
  have f := sub_eq_iff_eq_add.mp hq
  rw [e,f,map_add,map_mul,map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,
    Polynomial.aeval_C,mul_add,← mul_assoc,eps_mul_eps,zero_mul,zero_add] at hp
  have fstA (r : k) : (algebraMap k D r).fst = r := rfl
  have sndA (r : k) : (algebraMap k D r).snd = 0 := rfl
  have c : p.coeff 0 = 0 := by
    have h := congrArg TrivSqZeroExt.fst hp
    simpa [fstA] using h
  have d : a.coeff 0 = 0 := by
    have h := congrArg TrivSqZeroExt.snd hp
    simpa [DualNumber.snd_mul,fstA,sndA] using h
  exact ⟨q,by rw [e,f,c,d,map_zero,add_zero,add_zero]⟩

theorem square_dvd (z : J k) :
    ∃ q : P, eAxis k z.val = Polynomial.X * (Polynomial.X * q) :=
  epsTrunc k _ (by
    change ((Polynomial.aeval (ε : D)).toRingHom.comp (eAxis k)) z.val = 0
    rw [jet_axis]
    exact z.property)

theorem square_smul (a : S) (z : J k) :
    (eAxis k (a * z.val)).coeff 2 = (eAxis k a).coeff 0 * (eAxis k z.val).coeff 2 := by
  obtain ⟨q,hq⟩ := square_dvd k z
  rw [map_mul,hq,← mul_assoc,← mul_assoc,mul_comm (eAxis k a) Polynomial.X]
  rw [show Polynomial.X * eAxis k a * Polynomial.X * q =
    Polynomial.X * (Polynomial.X * (eAxis k a * q)) by ring]
  simp [Polynomial.coeff_X_mul]

end
end GLCJet.Excess

/-! Equality of two classes after Tor maps forces equality in M ⊗ J. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.MonoidalCategory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000

variable {R : Type u} [CommRing R]

open TensorProduct
variable (I : Ideal R) {M D : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup D] [Module R D] (a : R →ₗ[R] D)

theorem down_map (f : M →ₗ[R] M) (z : M ⊗[R] relations I) :
    down I M (f.rTensor (relations I) z) = f (down I M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul m w =>
    rw [LinearMap.rTensor_tmul,down,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
    change d₁ I w • f m = f (d₁ I w • m)
    rw [map_smul]

theorem equal_collect (he : Function.Exact (d₁ I) a) (hs : Function.Surjective a)
    (f g : M →ₗ[R] M)
    (z : M ⊗[R] relations I) (hz : down I M z = 0)
    (w : M ⊗[R] relations I) (hw : down I M w = 0)
    (h : move D f ((torIso I M a he hs).inv (cls (incoming I M) (down I M) z hz)) =
      move D g ((torIso I M a he hs).inv (cls (incoming I M) (down I M) w hw))) :
    (collect I).lTensor M (f.rTensor (relations I) z) =
      (collect I).lTensor M (g.rTensor (relations I) w) := by
  have hy : down I M (f.rTensor (relations I) z) = 0 := by rw [down_map,hz,map_zero]
  have hx : down I M (g.rTensor (relations I) w) = 0 := by rw [down_map,hw,map_zero]
  rw [tor_natural I a he hs f z hz _ hy rfl,tor_natural I a he hs g w hw _ hx rfl] at h
  have e := (ModuleCat.mono_iff_injective (torIso I M a he hs).inv).mp inferInstance h
  rw [cls,cls,Submodule.Quotient.eq] at e
  obtain ⟨v,hv⟩ := e
  change incoming I M v = f.rTensor (relations I) z - g.rTensor (relations I) w at hv
  have d := kill_incoming I M v
  rw [hv,map_sub] at d
  exact sub_eq_zero.mp d
end
end GLCJet.Excess

/-! A balanced, polynomial-valued detector on the free head. -/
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

local notation "P" => Polynomial k

theorem chart_axis (b : Bool) (a : S) :
    Polynomial.eval 0 (chart k b a) = Polynomial.C ((eAxis k a).coeff 0) := by
  have h : (Polynomial.evalRingHom (0 : P)).comp (chart k b).toRingHom =
      Polynomial.C.comp (Polynomial.constantCoeff.comp (eAxis k)) := by
    apply cone_ext k
    · intro c
      change Polynomial.eval 0 (chart k b (algebraMap k S c)) =
        Polynomial.C ((subst k Polynomial.C 0 Polynomial.X
          (north k (algebraMap k S c))).coeff 0)
      rw [AlgHom.commutes,AlgHom.commutes,subst_const]
      change Polynomial.eval 0 (Polynomial.C (Polynomial.C c)) = _
      simp
    · change Polynomial.eval 0 (chart k b (eC k)) = Polynomial.C ((eAxis k (eC k)).coeff 0)
      rw [axis_e]
      cases b <;> simp [chart,north_e,south_e,t]
    · change Polynomial.eval 0 (chart k b (fC k)) = Polynomial.C ((eAxis k (fC k)).coeff 0)
      rw [axis_f]
      cases b <;> simp [chart,north_f,south_f,t]
    · change Polynomial.eval 0 (chart k b (hC k)) = Polynomial.C ((eAxis k (hC k)).coeff 0)
      rw [axis_h]
      cases b <;> simp [chart,north_h,south_h,t]
  exact DFunLike.congr_fun h a

def quadPair : T →+ J k →+ P where
  toFun m :=
    { toFun := fun z => Polynomial.eval 0 m * Polynomial.C ((eAxis k z.val).coeff 2)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  map_zero' := by ext z; simp
  map_add' := by intros;ext z;simp [add_mul]

def quadRead (b : Bool) :
    letI := Module.compHom T (chart k b).toRingHom
    T ⊗[S] ↥(J k) →+ P :=
  letI := Module.compHom T (chart k b).toRingHom
  TensorProduct.liftAddHom (quadPair k) (by
    intro a m z
    change Polynomial.eval 0 (chart k b a * m) * Polynomial.C ((eAxis k z.val).coeff 2) =
      Polynomial.eval 0 m * Polynomial.C ((eAxis k (a*z.val)).coeff 2)
    rw [Polynomial.eval_mul,chart_axis,square_smul,map_mul]
    ring)

theorem quad_basis (b : Bool) (m : T) (r : J k) :
    letI := Module.compHom T (chart k b).toRingHom
    quadRead k b ((collect (J k)).lTensor T (m ⊗ₜ[S] Finsupp.single r 1)) =
      Polynomial.eval 0 m * Polynomial.C ((eAxis k r.val).coeff 2) := by
  rw [LinearMap.lTensor_tmul,collect_basis]
  rfl

theorem quad_values :
    (eAxis k (hRel k).val).coeff 2 = 0 ∧ (eAxis k (fRel k).val).coeff 2 = 0 ∧
    (eAxis k (squareRel k).val).coeff 2 = 1 := by
  simp [hRel,fRel,squareRel,axis_h,axis_f,map_pow,axis_e,Polynomial.coeff_X_pow]

end
end GLCJet.Excess

/-! Additional cycles involving the quadratic relation of the infinitesimal point. -/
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

local notation "P" => Polynomial k

attribute [local instance] pointModule

section
attribute [local instance] chartModule

def northExtraCycle : T ⊗[S] relations (J k) :=
  t k ⊗ₜ[S] Finsupp.single (hRel k) 1 +
  (2*x k) ⊗ₜ[S] Finsupp.single (squareRel k) 1

theorem northExtra_zero : down (J k) T (northExtraCycle k) = 0 := by
  rw [northExtraCycle,map_add,down_basis,down_basis]
  change north k (hC k) * t k + north k (eC k ^ 2) * (2*x k) = 0
  rw [north_h,map_pow,north_e]
  ring

def northExtra : affineTor k :=
  (affineIso k).inv (cls (incoming (J k) T) (down (J k) T)
    (northExtraCycle k) (northExtra_zero k))

end

section
attribute [local instance] reciprocalModule

def southExtraCycle : T ⊗[S] relations (J k) :=
  (1 : T) ⊗ₜ[S] Finsupp.single (squareRel k) 1 -
  (x k ^ 4 * t k) ⊗ₜ[S] Finsupp.single (fRel k) 1

theorem southExtra_zero : down (J k) T (southExtraCycle k) = 0 := by
  rw [southExtraCycle,map_sub,down_basis,down_basis]
  change south k (eC k ^ 2) * 1 - south k (fC k) * (x k ^ 4 * t k) = 0
  rw [map_pow,south_e,south_f]
  ring

def southExtra : reciprocalTor k :=
  (torIso (J k) T (aug k) (aug_exact k) (aug_onto k)).inv
    (cls (incoming (J k) T) (down (J k) T) (southExtraCycle k) (southExtra_zero k))

end
end
end GLCJet.Excess

/-! Only multiples killed by the vertical coordinate can enter the original span. -/
namespace GLCJet.Excess
open CategoryTheory TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2350000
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

local notation "P" => Polynomial k

attribute [local instance] pointModule

section
attribute [local instance] chartModule northAction

theorem north_separate (p q : T)
    (h : p • northExtra k = q • signedClass k) : t k ∣ p := by
  have e := equal_collect (J k) (aug k) (aug_exact k) (aug_onto k)
    (mult (north k).toRingHom p) (mult (north k).toRingHom q)
    _ (northExtra_zero k) _ (cycle k) h
  have r := congrArg (quadRead k false) e
  simp only [northExtraCycle,first,second,map_add,map_sub,LinearMap.rTensor_tmul] at r
  erw [quad_basis k false,quad_basis k false,quad_basis k false,quad_basis k false] at r
  rw [(quad_values k).1,(quad_values k).2.1,(quad_values k).2.2] at r
  have z : Polynomial.eval 0 p * (2 * Polynomial.X) = 0 := by
    simpa [mult,x,Polynomial.eval_mul] using r
  have hh : Polynomial.eval 0 p = 0 := (mul_eq_zero.mp z).resolve_right
    (mul_ne_zero (by norm_num) Polynomial.X_ne_zero)
  exact Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero p).trans hh)

end

section
attribute [local instance] reciprocalModule southAction

theorem south_separate (p q : T)
    (h : p • southExtra k = q • reciprocalClass k) : t k ∣ p := by
  have e := equal_collect (J k) (aug k) (aug_exact k) (aug_onto k)
    (mult (south k).toRingHom p) (mult (south k).toRingHom q)
    _ (southExtra_zero k) _ (reciprocal_zero k) h
  have r := congrArg (quadRead k true) e
  simp only [southExtraCycle,reciprocalCycle,map_sub,LinearMap.rTensor_tmul] at r
  erw [quad_basis k true,quad_basis k true,quad_basis k true,quad_basis k true] at r
  rw [(quad_values k).1,(quad_values k).2.1,(quad_values k).2.2] at r
  have hh : Polynomial.eval 0 p = 0 := by
    simpa [mult,Polynomial.eval_mul] using r
  exact Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero p).trans hh)

end
end
end GLCJet.Excess

/-! Explicit syzygies kill each new class under the vertical coordinate. -/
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

local notation "P" => Polynomial k

attribute [local instance] pointModule

section
attribute [local instance] chartModule northAction
theorem northExtra_kill : t k • northExtra k = 0 := by
  let H := Finsupp.single (hRel k) (1 : S)
  let E := Finsupp.single (squareRel k) (1 : S)
  apply via_relation (J k) (aug k) (aug_exact k) (aug_onto k)
    (mult (north k).toRingHom (t k)) _ (northExtra_zero k)
    ((eC k ^ 2) • H + (-hC k) • E) _ (1 : T)
  · rw [northExtraCycle,map_add,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      tmul_add,tmul_smul,tmul_smul]
    change (t k * t k) ⊗ₜ[S] H + (t k * (2*x k)) ⊗ₜ[S] E =
      (north k (eC k ^ 2) * 1) ⊗ₜ[S] H + (north k (-hC k) * 1) ⊗ₜ[S] E
    rw [map_pow,north_e,map_neg,north_h,pow_two,mul_one,mul_one,
      show t k * (2*x k) = -(-2*x k*t k) by ring]
  · dsimp [H,E]
    rw [map_add,map_smul,map_smul,dbasis,dbasis]
    change eC k ^ 2 * hC k + -hC k * eC k ^ 2 = 0
    ring
end

section
attribute [local instance] reciprocalModule southAction

theorem southExtra_kill : t k • southExtra k = 0 := by
  let F := Finsupp.single (fRel k) (1 : S)
  let E := Finsupp.single (squareRel k) (1 : S)
  apply via_relation (J k) (aug k) (aug_exact k) (aug_onto k)
    (mult (south k).toRingHom (t k)) _ (southExtra_zero k)
    (fC k • E - (eC k ^ 2) • F) _ (1 : T)
  · have e : mult (south k).toRingHom (t k) 1 = fC k • (1 : T) := by
      change t k * 1 = south k (fC k) * 1
      rw [south_f]
    have g : mult (south k).toRingHom (t k) (x k ^ 4 * t k) =
        (eC k ^ 2) • (1 : T) := by
      change t k * (x k ^ 4 * t k) = south k (eC k ^ 2) * 1
      rw [map_pow,south_e]
      ring
    simp only [southExtraCycle,map_sub,LinearMap.rTensor_tmul,e,g,tmul_sub,tmul_smul,TensorProduct.smul_tmul',F,E]
  · dsimp [F,E]
    rw [map_sub,map_smul,map_smul,dbasis,dbasis]
    exact sub_eq_zero.mpr (mul_comm _ _)
end
end
end GLCJet.Excess

/-! Independence of the two columns in each affine Tor group. -/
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

local notation "P" => Polynomial k

attribute [local instance] northAction southAction

theorem north_disjoint :
    Disjoint (Submodule.span T {northExtra k}) (northSpan k) :=
  disjoint_axis _ _ (northExtra_kill k) (north_separate k)

theorem south_disjoint :
    Disjoint (Submodule.span T {southExtra k}) (southSpan k) :=
  disjoint_axis _ _ (southExtra_kill k) (south_separate k)

theorem north_two :
    Function.Injective (twoMap (A := P) (signedClass k) (northExtra k)) :=
  twoMap_injective _ _ (north_separate k) (north_inj k)

theorem south_two :
    Function.Injective (twoMap (A := P) (reciprocalClass k) (southExtra k)) :=
  twoMap_injective _ _ (south_separate k) (south_inj k)

end
end GLCJet.Excess
