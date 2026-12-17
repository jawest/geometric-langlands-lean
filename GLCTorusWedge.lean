import GLCTorusExterior

/-! # Universal exterior comparison for the torus

Laurent sums with exterior coefficients multiply by convolution. The frame
extends by the universal property of the exterior algebra. In reverse, a
constant covector becomes its sum of dlogs and weights become characters.
-/

open ExteriorAlgebra KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {m n r p q : ℕ}

abbrev Actual (n : ℕ) := ExteriorAlgebra (R k n) (Ω[R k n⁄k])
abbrev Log (n : ℕ) := AddMonoidAlgebra (E k n) (W n)

def scalars : R k n →ₐ[k] Log k n :=
  AddMonoidAlgebra.lift k _ _ (AddMonoidAlgebra.of _ _)

theorem scalars_single (w : W n) (a : k) :
    scalars k (Finsupp.single w a) = Finsupp.single w (algebraMap k (E k n) a) := by
  rw [scalars, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.of_apply]
  change a • Finsupp.single w (1 : E k n) = _
  rw [Finsupp.smul_single]
  simp [Algebra.smul_def]

theorem scalars_eq (a : R k n) : scalars k a = ofFunction k a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Finsupp.ext fun w => (map_zero (algebraMap k (E k n))).symm
  | add a b ha hb =>
    rw [map_add, ha, hb]
    exact Finsupp.ext fun w => (map_add (algebraMap k (E k n)) (a w) (b w)).symm
  | single w a =>
    rw [scalars_single, ofFunction, Finsupp.mapRange_single]

theorem central (a : R k n) (x : Log k n) : scalars k a * x = x * scalars k a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | single w a =>
    rw [scalars_single]
    apply Finsupp.ext
    intro v
    rw [AddMonoidAlgebra.single_mul_apply, AddMonoidAlgebra.mul_single_apply,
      Algebra.commutes, sub_eq_add_neg, add_comm]

/-- Scalar extension by central functions, scoped to the logarithmic model. -/
scoped instance logAlgebra : Algebra (R k n) (Log k n) :=
  RingHom.toAlgebra' (scalars k).toRingHom (central k)

theorem log_scalar (a : R k n) : algebraMap (R k n) (Log k n) a = scalars k a := rfl

theorem ofOne_add (ω η : Ω[R k n⁄k]) : ofOne k (ω + η) = ofOne k ω + ofOne k η := by
  apply Finsupp.ext
  intro w
  rw [Finsupp.add_apply, ofOne_apply, ofOne_apply, ofOne_apply, ← map_add, map_add (coords k)]
  rfl

theorem ofOne_scalar (a : R k n) (ω : Ω[R k n⁄k]) :
    ofOne k (a • ω) = scalars k a * (show Log k n from ofOne k ω) := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, zero_mul, zero_smul]; simpa using ofOne_sub k ω ω
  | add a b ha hb => rw [add_smul, ofOne_add, ha, hb, map_add, add_mul]
  | single v a =>
    rw [scalars_single]
    apply Finsupp.ext
    intro w
    rw [ofOne_apply, AddMonoidAlgebra.single_mul_apply, ofOne_apply,
      ← Algebra.smul_def, ← map_smul, map_smul (coords k)]
    congr 1
    funext i
    exact AddMonoidAlgebra.single_mul_apply a v (coords k ω i) w

def linearOne : (Ω[R k n⁄k]) →ₗ[R k n] Log k n where
  toFun := ofOne k
  map_add' := ofOne_add k
  map_smul' := ofOne_scalar k

theorem degree_induction {C : Log k n → Prop} (x : Log k n) (hx : Degree k p x)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (single : ∀ w v, v ∈ ⋀[k]^p (Fin n → k) → C (Finsupp.single w v)) : C x := by
  induction x using Finsupp.induction with
  | zero => exact zero
  | single_add w v x hw _ ih =>
    apply add
    · apply single
      simpa [Finsupp.not_mem_support_iff.mp hw] using hx w
    · apply ih
      intro u
      by_cases h : w = u
      · subst u
        rw [Finsupp.not_mem_support_iff.mp hw]
        exact Submodule.zero_mem _
      · simpa [Finsupp.single_eq_of_ne h] using hx u

theorem skew_one (x y : Log k n) (hx : Degree k 1 x) (hy : Degree k 1 y) :
    x * y + y * x = 0 := by
  refine degree_induction k (C := fun z => z * y + y * z = 0) x hx (by simp) ?_ ?_
  · intro a b ha hb
    rw [add_mul, mul_add, add_add_add_comm, ha, hb, zero_add]
  intro w v hv
  rw [exteriorPower, pow_one] at hv
  obtain ⟨v, rfl⟩ := hv
  let t : Log k n := Finsupp.single w (ι k v)
  refine degree_induction k (C := fun z => t * z + z * t = 0) y hy (by simp) ?_ ?_
  · intro a b ha hb
    rw [add_mul, mul_add, add_add_add_comm, ha, hb, zero_add]
  intro u b hb
  rw [exteriorPower, pow_one] at hb
  obtain ⟨b, rfl⟩ := hb
  unfold t
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    add_comm u w, ← Finsupp.single_add, ι_add_mul_swap, Finsupp.single_zero]

theorem square_one (x : Log k n) (hx : Degree k 1 x) : x * x = 0 := by
  refine (degree_induction k (C := fun z => Degree k 1 z ∧ z * z = 0) x hx
    ⟨fun _ => Submodule.zero_mem _, zero_mul _⟩ ?_ ?_).2
  · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨fun w => Submodule.add_mem _ (ha w) (hb w), ?_⟩
    rw [add_mul, mul_add, mul_add, ea, eb, zero_add, add_zero, skew_one k a b ha hb]
  · intro w v hv
    constructor
    · intro u
      by_cases h : w = u
      · subst u; rw [Finsupp.single_eq_same]; exact hv
      · rw [Finsupp.single_eq_of_ne h]; exact Submodule.zero_mem _
    rw [exteriorPower, pow_one] at hv
    obtain ⟨v, rfl⟩ := hv
    rw [AddMonoidAlgebra.single_mul_single, ι_sq_zero]
    exact Finsupp.single_zero _

def encode : Actual k n →ₐ[R k n] Log k n :=
  lift (R k n) ⟨linearOne k, fun ω => square_one k _ (ofOne_degree k ω)⟩

theorem encode_one (ω : Ω[R k n⁄k]) : encode k (ι (R k n) ω) = ofOne k ω :=
  by rw [encode, lift_ι_apply]; rfl

theorem encode_function (f : R k n) :
    encode k (algebraMap (R k n) (Actual k n) f) = scalars k f :=
  (encode k).commutes f

def fixedOne : (Fin n → k) →ₗ[k] (Ω[R k n⁄k]) where
  toFun v := assemble k (fun i => algebraMap k (R k n) (v i))
  map_add' v u := by
    rw [← map_add]
    congr 1
    funext i
    exact map_add (algebraMap k (R k n)) _ _
  map_smul' a v := by
    rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
    congr 1
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]

theorem fixed_coords (v : Fin n → k) (i : Fin n) :
    coords k (fixedOne k v) i = algebraMap k (R k n) (v i) :=
  congrFun (coords_assemble k _) i

theorem fixed_symbol (w : W n) : fixedOne k (symbol k w) = logWeight k w := by
  apply (frame k).injective
  change coords k _ = coords k _
  funext i
  rw [fixed_coords, coords_log, symbol, map_intCast]

def fixed : E k n →ₐ[k] Actual k n :=
  lift k ⟨((ι (R k n) : (Ω[R k n⁄k]) →ₗ[R k n] Actual k n).restrictScalars k).comp
    (fixedOne k), fun v => ι_sq_zero (fixedOne k v)⟩

theorem fixed_ι (v : Fin n → k) : fixed k (ι k v) = ι (R k n) (fixedOne k v) := by
  rw [fixed, lift_ι_apply]
  rfl

def decode : Log k n →ₐ[k] Actual k n :=
  AddMonoidAlgebra.liftNCAlgHom (fixed k)
    ((algebraMap (R k n) (Actual k n)).toMonoidHom.comp (AddMonoidAlgebra.of _ _))
    (fun x y => (Algebra.commutes (AddMonoidAlgebra.of k (W n) y) (fixed k x)).symm)

theorem decode_single (w : W n) (v : E k n) :
    decode k (Finsupp.single w v) = fixed k v * algebraMap (R k n) (Actual k n) (χ k w) :=
  AddMonoidAlgebra.liftNC_single (fixed k).toRingHom.toAddMonoidHom
    ((algebraMap (R k n) (Actual k n)).toMonoidHom.comp (AddMonoidAlgebra.of _ _)) w v

theorem decode_scalars (f : R k n) :
    decode k (scalars k f) = algebraMap (R k n) (Actual k n) f := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM w =>
    change decode k (scalars k (χ k w)) = _
    rw [χ, scalars_single, map_one, decode_single, map_one, one_mul]
    rfl
  | hadd f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | hsmul a f hf =>
    rw [map_smul, map_smul, hf, Algebra.smul_def a f, map_mul,
      ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]

theorem decode_encode_one (ω : Ω[R k n⁄k]) :
    decode k (encode k (ι (R k n) ω)) = ι (R k n) ω := by
  rw [expand k ω, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Algebra.smul_def, map_mul, encode_function, encode_one,
    ofOne_log, map_mul, decode_scalars, decode_single, fixed_ι, fixed_symbol,
    χ_zero, map_one, mul_one]

theorem decode_encode (x : Actual k n) : decode k (encode k x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap f => rw [encode_function, decode_scalars]
  | ι ω => exact decode_encode_one k ω
  | mul _ _ a b => rw [map_mul, map_mul, a, b]
  | add _ _ a b => rw [map_add, map_add, a, b]

theorem encode_fixed (v : E k n) : encode k (fixed k v) = Finsupp.single 0 v := by
  induction v using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k (R k n) (Actual k n),
      encode_function, AlgHom.commutes]
    rfl
  | ι v =>
    rw [fixed_ι, encode_one]
    exact ofOne_constant k _ _ (fixed_coords k v)
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb, AddMonoidAlgebra.single_mul_single, zero_add]
  | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.single_add]

theorem encode_decode (x : Log k n) : encode k (decode k x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add _ _ a b => rw [map_add, map_add, a, b]
  | single w v =>
    rw [decode_single, map_mul, encode_fixed, encode_function, χ, scalars_single, map_one,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

def comparison : Actual k n ≃ₐ[R k n] Log k n :=
  AlgEquiv.ofBijective (encode k) ⟨Function.LeftInverse.injective (decode_encode k),
    Function.RightInverse.surjective (encode_decode k)⟩

end
end GLCTorusFrame
