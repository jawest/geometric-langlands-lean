import GLCJetTorQuadratic

/-! Generators of the ideal used by the actual resolution at the upper point. -/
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

theorem ideal_three (z : J k) :
    ∃ a b c : S, z.val = a * fC k + b * hC k + c * (eC k ^ 2) := by
  let I : Ideal S := Ideal.span {fC k, hC k, eC k ^ 2}
  let π := Ideal.Quotient.mk I
  let φ := Polynomial.eval₂RingHom (π.comp (algebraMap k S)) (π (eC k))
  have rel : φ.comp (eAxis k) = π := by
    apply cone_ext k
    · intro a
      change Polynomial.eval₂ _ _ (subst k Polynomial.C 0 Polynomial.X
        (north k (algebraMap k S a))) = _
      rw [AlgHom.commutes,subst_const,Polynomial.eval₂_C]
      rfl
    · rw [RingHom.comp_apply,axis_e]
      exact Polynomial.eval₂_X _ _
    · rw [RingHom.comp_apply,axis_f,map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp) :
        fC k ∈ I)).symm
    · rw [RingHom.comp_apply,axis_h,map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp) :
        hC k ∈ I)).symm
  have hz : z.val ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π z.val = 0
    obtain ⟨q,hq⟩ := square_dvd k z
    have hx : φ Polynomial.X = π (eC k) := Polynomial.eval₂_X _ _
    have h2 : π (eC k ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp) : eC k ^ 2 ∈ I)
    rw [← rel,RingHom.comp_apply,hq,map_mul,map_mul,hx,← mul_assoc,
      ← pow_two,← map_pow,h2,zero_mul]
  change z.val ∈ Submodule.span S {fC k,hC k,eC k ^ 2} at hz
  rw [Submodule.span_insert,Submodule.span_insert,Submodule.mem_sup] at hz
  obtain ⟨u,hu,v,hv,huv⟩ := hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨w,hw,m,hm,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨a,b,c,huv.symm.trans (add_assoc _ _ _).symm⟩

end
end GLCJet.Excess

/-! Reduce a tensor in the free head modulo the actual incoming syzygy map. -/
namespace GLCJet.Excess
open TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
variable {R : Type u} [CommRing R] (I : Ideal R)
variable (M : Type u) [AddCommGroup M] [Module R M]
variable (F H E : I)

def tripleRow (a b c : M) : M ⊗[R] relations I :=
  a ⊗ₜ[R] Finsupp.single F 1 + b ⊗ₜ[R] Finsupp.single H 1 +
  c ⊗ₜ[R] Finsupp.single E 1

theorem reduce_three
    (gens : ∀ z : I, ∃ a b c : R, z.val = a * F.val + b * H.val + c * E.val)
    (z : M ⊗[R] relations I) :
    ∃ (a b c : M) (w : M ⊗[R] syzygies I),
      z = tripleRow I M F H E a b c + incoming I M w := by
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨0,0,0,0,?_⟩
    simp [tripleRow]
  | add _ _ ih jh =>
    obtain ⟨a,b,c,u,rfl⟩ := ih
    obtain ⟨d,e,f,v,rfl⟩ := jh
    refine ⟨a+d,b+e,c+f,u+v,?_⟩
    rw [map_add,add_add_add_comm]
    simp only [tripleRow,add_tmul]
    ac_rfl
  | tmul m r =>
    obtain ⟨a,b,c,e⟩ := gens (collect I r)
    let p : relations I := a • Finsupp.single F 1 + b • Finsupp.single H 1 +
      c • Finsupp.single E 1
    have hp : d₁ I (r - p) = 0 := by
      dsimp only [p]
      rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul,dbasis,dbasis,dbasis]
      exact sub_eq_zero.mpr e
    obtain ⟨w,hw⟩ := (exact_at_one I _).mp hp
    refine ⟨a • m,b • m,c • m,m ⊗ₜ[R] w,?_⟩
    have hs : tripleRow I M F H E (a • m) (b • m) (c • m) = m ⊗ₜ[R] p := by
      simp only [tripleRow,p,tmul_add,tmul_smul,TensorProduct.smul_tmul']
    rw [hs,incoming,LinearMap.lTensor_tmul,hw,tmul_sub,add_sub_cancel]

theorem triple_down (a b c : M) :
    down I M (tripleRow I M F H E a b c) = F.val • a + H.val • b + E.val • c := by
  rw [tripleRow,map_add,map_add,down_basis,down_basis,down_basis]

end
end GLCJet.Excess

/-! Solve the two rows in the project's signed (f,h,e²) order. -/
namespace GLCJet.Excess
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
variable (k : Type u) [Field k] [CharZero k]
local notation "T" => Polynomial (Polynomial k)
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

local notation "P" => Polynomial k

omit [CharZero k] in
theorem fiber_cancel : t k ≠ 0 := Polynomial.X_ne_zero

theorem north_row (a b c : T)
    (e : -(x k)^2 * t k * a + -2 * x k * t k * b + t k ^ 2 * c = 0) :
    ∃ p q : T, a = p * 2 ∧ b = q * t k - p * x k ∧ c = q * (2 * x k) := by
  have v : x k * (x k * a + 2 * b) = t k * c := by
    apply mul_left_cancel₀ (fiber_cancel k)
    apply sub_eq_zero.mp
    calc
      _ = -(-(x k)^2 * t k * a + -2 * x k * t k * b + t k ^ 2 * c) := by ring
      _ = 0 := by rw [e,neg_zero]
  have h : t k ∣ x k * a + 2 * b := by
    apply Polynomial.X_dvd_iff.mpr
    have h₀ := congrArg (Polynomial.eval (0 : P)) v
    have ht : Polynomial.eval (0:P) (t k * c) = 0 := by
      rw [Polynomial.eval_mul,t,Polynomial.eval_X,zero_mul]
    rw [ht,Polynomial.eval_mul,x,Polynomial.eval_C] at h₀
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact (mul_eq_zero.mp h₀).resolve_left Polynomial.X_ne_zero
  obtain ⟨d,hd⟩ := h
  have hc : c = x k * d := by
    apply mul_left_cancel₀ (fiber_cancel k)
    rw [← v,hd,mul_left_comm]
  have two : IsUnit (2 : T) := by
    simpa using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map (algebraMap k T)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp two
  refine ⟨a*u,d*u,by rw [mul_assoc,hu,mul_one],?_,?_⟩
  · apply two.mul_left_inj.mp
    calc
      _ = (x k * a + 2 * b) - x k * a := by ring
      _ = t k * d - x k * a := by rw [hd]
      _ = (d*u*t k - a*u*x k) * 2 := by
        conv_lhs => rw [← mul_one (t k * d - x k * a),← hu]
        ring
  · rw [hc]
    calc
      _ = (x k * d) * (u * 2) := by rw [hu,mul_one]
      _ = _ := by ring

omit [CharZero k] in
theorem south_row (a b c : T)
    (e : t k * a + 2 * x k * t k * b + (-(x k)^2 * t k) ^ 2 * c = 0) :
    a = (-b) * (x k * 2) - c * (x k ^ 4 * t k) := by
  apply mul_left_cancel₀ (fiber_cancel k)
  apply sub_eq_zero.mp
  calc
    _ = t k * a + 2 * x k * t k * b + (-(x k)^2 * t k) ^ 2 * c := by ring
    _ = 0 := e

end
end GLCJet.Excess

/-! Pass a solution of the three-coordinate row through the actual Tor comparison. -/
namespace GLCJet.Excess
open TensorProduct CategoryTheory
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512

variable {R : Type u} [CommRing R]
variable (I : Ideal R) {M D : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup D] [Module R D] (a : R →ₗ[R] D)

section
variable {A N C : Type u} [AddCommGroup A] [AddCommGroup N] [AddCommGroup C]
  [Module R A] [Module R N] [Module R C] (u : A →ₗ[R] N) (v : N →ₗ[R] C)

theorem lift_rep {V : ModuleCat.{u} R} (e : V ≅ ModuleCat.of R (middle u v)) (z : V) :
    ∃ (r : N) (hr : v r = 0), z = e.inv (cls u v r hr) := by
  obtain ⟨m,h⟩ := (ModuleCat.epi_iff_surjective e.inv).mp inferInstance z
  change middle u v at m
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective (boundaries u v) m
  exact ⟨r.val,r.property,h.symm⟩

theorem sum_rep (r x y : N) (hr : v r = 0) (hx : v x = 0) (hy : v y = 0)
    (l : A) (e : r = x + y + u l) :
    cls u v r hr = cls u v x hx + cls u v y hy := by
  rw [cls,cls,cls,← Submodule.Quotient.mk_add,Submodule.Quotient.eq]
  refine ⟨l,?_⟩
  change u l = r - (x + y)
  rw [e,add_sub_cancel_left]
end

theorem tor_generate (he : Function.Exact (d₁ I) a) (hs : Function.Surjective a)
    (F H E : I)
    (gens : ∀ z : I, ∃ u v w : R, z.val = u * F.val + v * H.val + w * E.val)
    (x : M ⊗[R] relations I) (hx : down I M x = 0)
    (y : M ⊗[R] relations I) (hy : down I M y = 0)
    (act : M → M →ₗ[R] M)
    (solve : ∀ u v w : M, F.val • u + H.val • v + E.val • w = 0 →
      ∃ p q : M, tripleRow I M F H E u v w =
        (act p).rTensor (relations I) x + (act q).rTensor (relations I) y)
    (z : ((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj (ModuleCat.of R D)) :
    ∃ p q : M, z =
      move D (act p) ((torIso I M a he hs).inv (cls (incoming I M) (down I M) x hx)) +
      move D (act q) ((torIso I M a he hs).inv (cls (incoming I M) (down I M) y hy)) := by
  obtain ⟨r,hz,hr⟩ := lift_rep (incoming I M) (down I M) (torIso I M a he hs) z
  obtain ⟨u,v,w,l,hl⟩ := reduce_three I M F H E gens r
  have hzero := hz
  rw [hl,map_add,chain,add_zero,triple_down] at hzero
  obtain ⟨p,q,hpq⟩ := solve u v w hzero
  refine ⟨p,q,?_⟩
  have hx' : down I M ((act p).rTensor (relations I) x) = 0 := by
    rw [down_map,hx,map_zero]
  have hy' : down I M ((act q).rTensor (relations I) y) = 0 := by
    rw [down_map,hy,map_zero]
  rw [tor_natural I a he hs (act p) x hx _ hx' rfl,
      tor_natural I a he hs (act q) y hy _ hy' rfl,← map_add]
  refine hr.trans ?_
  apply congrArg (torIso I M a he hs).inv
  exact sum_rep _ _ _ _ _ hz hx' hy' l (hl.trans (congrArg (· + incoming I M l) hpq))

end
end GLCJet.Excess

/-! The two pairs of actual classes generate each affine Tor₁ group. -/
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

theorem north_all (z : affineTor k) :
    ∃ p q : T, z = p • signedClass k + q • northExtra k := by
  refine tor_generate (J k) (aug k) (aug_exact k) (aug_onto k)
    (fRel k) (hRel k) (squareRel k) (ideal_three k) _ (cycle k) _
    (northExtra_zero k) (mult (north k).toRingHom) ?_ z
  intro a b c e
  change north k (fC k) * a + north k (hC k) * b + north k (eC k ^ 2) * c = 0 at e
  rw [north_f,north_h,map_pow,north_e] at e
  obtain ⟨p,q,h₁,h₂,h₃⟩ := north_row k a b c e
  refine ⟨p,q,?_⟩
  rw [tripleRow,h₁,h₂,h₃,sub_tmul,first,second,northExtraCycle,map_sub,map_add]
  simp only [LinearMap.rTensor_tmul,mult,LinearMap.coe_mk,AddHom.coe_mk,sub_eq_add_neg]
  simp only [add_assoc]
  exact congrArg (_ + ·) (add_left_comm _ _ _)
end

section
attribute [local instance] reciprocalModule southAction

theorem south_all (z : reciprocalTor k) :
    ∃ p q : T, z = p • reciprocalClass k + q • southExtra k := by
  refine tor_generate (J k) (aug k) (aug_exact k) (aug_onto k)
    (fRel k) (hRel k) (squareRel k) (ideal_three k) _ (reciprocal_zero k) _
    (southExtra_zero k) (mult (south k).toRingHom) ?_ z
  intro a b c e
  change south k (fC k) * a + south k (hC k) * b + south k (eC k ^ 2) * c = 0 at e
  rw [south_f,south_h,map_pow,south_e] at e
  refine ⟨-b,c,?_⟩
  rw [tripleRow,south_row k a b c e,sub_tmul,reciprocalCycle,southExtraCycle,map_sub,map_sub]
  simp only [LinearMap.rTensor_tmul,mult,LinearMap.coe_mk,AddHom.coe_mk,mul_one,
    neg_tmul,sub_eq_add_neg,neg_neg]
  simp only [add_assoc]
  exact congrArg (_ + ·) (add_comm _ _)
end

end
end GLCJet.Excess

/-! The maps of the two reduced axes onto actual affine Tor₁ are bijective. -/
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

theorem north_basis :
    Function.Bijective (twoMap (A := P) (signedClass k) (northExtra k)) := by
  refine ⟨north_two k,?_⟩
  intro z
  obtain ⟨p,q,e⟩ := north_all k z
  rw [axis_reduce _ (north_kill k) p,axis_reduce _ (northExtra_kill k) q] at e
  exact ⟨(p.coeff 0,q.coeff 0),e.symm⟩

theorem south_basis :
    Function.Bijective (twoMap (A := P) (reciprocalClass k) (southExtra k)) := by
  refine ⟨south_two k,?_⟩
  intro z
  obtain ⟨p,q,e⟩ := south_all k z
  rw [axis_reduce _ (south_kill k) p,axis_reduce _ (southExtra_kill k) q] at e
  exact ⟨(p.coeff 0,q.coeff 0),e.symm⟩

theorem signed_unique (p q : P) :
    Polynomial.C p • signedClass k + Polynomial.C q • northExtra k =
      Polynomial.C p • signedClass k - Polynomial.C q • northExtra k ↔ q = 0 := by
  rw [sub_eq_add_neg,← neg_smul,← map_neg]
  constructor
  · intro h
    have g : (p,q) = (p,-q) := by
      apply (north_basis k).1
      exact h
    have hq : q = -q := congrArg Prod.snd g
    have hz : (2:P) * q = 0 := by rw [two_mul,← sub_neg_eq_add,← hq,sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · rintro rfl
    rw [neg_zero]

end
end GLCJet.Excess
