import GLCTorusGraded

/-! # Integral monomial maps on all exterior degrees

Weights move by the lattice map, while exterior coefficients move by its
scalar extension. Different weights can collide, including at the unit.
-/

open GLC1.ProjectiveLine.Forms
open ExteriorAlgebra KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {m n r p q : ℕ}

def encodeK : Actual k n →ₐ[k] Log k n where
  __ := (encode k).toRingHom
  commutes' a := by
    change encode k _ = _
    rw [IsScalarTower.algebraMap_apply k (R k n) (Actual k n), encode_function, AlgHom.commutes]

theorem encodeK_apply (x : Actual k n) : encodeK k x = encode k x := rfl

def cotangent (f : W m →+ W n) : (Fin m → k) →ₗ[k] (Fin n → k) where
  toFun v := ∑ i, v i • symbol k (f (axis i))
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

theorem cotangent_symbol (f : W m →+ W n) (w : W m) :
    cotangent k f (symbol k w) = symbol k (f w) := by
  funext i
  conv_rhs => rw [← decompose w, map_sum]
  simp only [map_zsmul, Pi.smul_apply]
  simp only [cotangent, LinearMap.coe_mk, AddHom.coe_mk, symbol, Finset.sum_apply,
    map_zsmul, Pi.smul_apply, smul_eq_mul, Int.cast_sum]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_id]

theorem symbol_axis (i : Fin n) : symbol k (axis i) = Pi.basisFun k (Fin n) i := by
  ext j
  simp [symbol, axis, Pi.basisFun_apply, Pi.single_apply]

theorem cotangent_comp (f : W m →+ W n) (g : W n →+ W r) :
    cotangent k (g.comp f) = (cotangent k g).comp (cotangent k f) := by
  apply (Pi.basisFun k (Fin m)).ext
  intro i
  rw [← symbol_axis, LinearMap.comp_apply, cotangent_symbol, cotangent_symbol, cotangent_symbol]
  rfl

theorem cotangent_id (n : ℕ) :
    cotangent k (AddMonoidHom.id (W n)) = LinearMap.id := by
  apply (Pi.basisFun k (Fin n)).ext
  intro i
  rw [← symbol_axis, cotangent_symbol]
  rfl

def wedgePull (f : W m →+ W n) : E k m →ₐ[k] E k n :=
  ExteriorAlgebra.map (cotangent k f)

theorem wedgePull_degree (f : W m →+ W n) {x : E k m} (hx : x ∈ ⋀[k]^p (Fin m → k)) :
    wedgePull k f x ∈ ⋀[k]^p (Fin n → k) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [AlgHom.commutes, exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, wedgePull, map_apply_ι]
    exact left_grade k _ ih

def logPull (f : W m →+ W n) : Log k m →ₐ[k] Log k n :=
  AddMonoidAlgebra.liftNCAlgHom
    (AddMonoidAlgebra.singleZeroAlgHom.comp (wedgePull k f))
    (((scalars k).comp (monomial k f)).toMonoidHom.comp (AddMonoidAlgebra.of _ _))
    (fun _ y => (central k (monomial k f (AddMonoidAlgebra.of k (W m) y)) _).symm)

theorem logPull_single (f : W m →+ W n) (w : W m) (v : E k m) :
    logPull k f (Finsupp.single w v) = Finsupp.single (f w) (wedgePull k f v) := by
  have h : logPull k f (Finsupp.single w v) =
      (show Log k n from Finsupp.single 0 (wedgePull k f v)) * scalars k (monomial k f (χ k w)) :=
    AddMonoidAlgebra.liftNC_single
      (AddMonoidAlgebra.singleZeroAlgHom.comp (wedgePull k f) : E k m →ₐ[k] Log k n).toRingHom.toAddMonoidHom
      (((scalars k).comp (monomial k f)).toMonoidHom.comp (AddMonoidAlgebra.of _ _)) w v
  rw [h, monomial_χ, χ, scalars_single, map_one, AddMonoidAlgebra.single_mul_single,
    zero_add, mul_one]

theorem logPull_comp (f : W m →+ W n) (g : W n →+ W r) (x : Log k m) :
    logPull k (g.comp f) x = logPull k g (logPull k f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add, map_add, map_add, a, b]
  | single w v =>
    rw [logPull_single, logPull_single, logPull_single, wedgePull, cotangent_comp,
      ← map_comp_map]
    rfl

theorem logPull_id (x : Log k n) : logPull k (AddMonoidHom.id _) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | add _ _ a b => rw [map_add, a, b]
  | single w v => rw [logPull_single, wedgePull, cotangent_id, ExteriorAlgebra.map_id]; rfl

theorem logPull_degree (f : W m →+ W n) {x : Log k m} (hx : Degree k p x) :
    Degree k p (logPull k f x) := by
  refine degree_induction k (C := fun z => Degree k p (logPull k f z)) x hx ?_ ?_ ?_
  · dsimp only; rw [map_zero]; exact fun _ => Submodule.zero_mem _
  · intro a b ha hb; rw [map_add]; exact degree_add k ha hb
  intro w v hv
  rw [logPull_single]
  intro u
  by_cases h : f w = u
  · subst u; rw [Finsupp.single_eq_same]; exact wedgePull_degree k f hv
  · rw [Finsupp.single_eq_of_ne h]; exact Submodule.zero_mem _

def actualPull (f : W m →+ W n) : Actual k m →ₐ[k] Actual k n :=
  (decode k).comp ((logPull k f).comp (encodeK k))

theorem actualPull_apply (f : W m →+ W n) (x : Actual k m) :
    actualPull k f x = decode k (logPull k f (encode k x)) := rfl

theorem encode_natural (f : W m →+ W n) (x : Actual k m) :
    encode k (actualPull k f x) = logPull k f (encode k x) :=
  encode_decode k _

theorem actualPull_degree (f : W m →+ W n) {x : Actual k m} (hx : x ∈ Piece k m p) :
    actualPull k f x ∈ Piece k n p :=
  decode_degree k (logPull_degree k f (encode_degree k hx))

theorem actualPull_comp (f : W m →+ W n) (g : W n →+ W r) (x : Actual k m) :
    actualPull k (g.comp f) x = actualPull k g (actualPull k f x) := by
  rw [actualPull_apply, actualPull_apply k g, encode_natural, logPull_comp]

theorem actualPull_id (x : Actual k n) : actualPull k (AddMonoidHom.id _) x = x := by
  rw [actualPull_apply, logPull_id, decode_encode]

theorem actualPull_function (f : W m →+ W n) (a : R k m) :
    actualPull k f (algebraMap (R k m) (Actual k m) a) =
      algebraMap (R k n) (Actual k n) (monomial k f a) := by
  rw [actualPull_apply, encode_function, ← decode_scalars]
  congr 1
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single w v =>
    rw [scalars_single, logPull_single, AlgHom.commutes,
      show monomial k f (Finsupp.single w v) = Finsupp.single (f w) v from Finsupp.mapDomain_single,
      scalars_single]

theorem actualPull_log (f : W m →+ W n) (w : W m) :
    actualPull k f (ι (R k m) (logWeight k w)) = ι (R k n) (logWeight k (f w)) := by
  rw [actualPull_apply, encode_one, ofOne_log, logPull_single, map_zero, wedgePull,
    map_apply_ι, cotangent_symbol, decode_single, fixed_ι, fixed_symbol, χ_zero, map_one, mul_one]

theorem actualPull_one (f : W m →+ W n) (ω : Ω[R k m⁄k]) :
    actualPull k f (ι (R k m) ω) = ι (R k n) (pullForm k (monomial k f) ω) := by
  rw [expand k ω, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul (ι (R k m)), pullForm_smul, map_smul (ι (R k n)), Algebra.smul_def, Algebra.smul_def, map_mul,
    actualPull_function, actualPull_log, pull_log]

theorem actualPull_wedge (f : W m →+ W n) (v : Fin p → Ω[R k m⁄k]) :
    actualPull k f (ιMulti (R k m) p v) =
      ιMulti (R k n) p (fun i => pullForm k (monomial k f) (v i)) := by
  induction p with
  | zero => rw [ιMulti_zero_apply, ιMulti_zero_apply, map_one]
  | succ p ih =>
    rw [ιMulti_succ_apply, ιMulti_succ_apply, map_mul, actualPull_one, ih]
    rfl

end
end GLCTorusFrame
