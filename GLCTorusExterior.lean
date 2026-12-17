import GLCTorusKoszul
import GLCTorusMonomial

/-! # Finite Laurent sums of exterior forms and their weight contraction

The p-th term consists of finite sums of characters with coefficients in
the p-th exterior power of the logarithmic coordinate span. In degree one
the coefficients are exactly those of the universal Kähler frame.
-/

open ExteriorAlgebra KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {n p : ℕ}

abbrev Forms (n : ℕ) := W n →₀ E k n

def Degree (p : ℕ) (x : Forms k n) : Prop := ∀ w, x w ∈ ⋀[k]^p (Fin n → k)

def blocks (F : W n → E k n →ₗ[k] E k n) : Forms k n →ₗ[k] Forms k n where
  toFun x := Finsupp.onFinset x.support (fun w => F w (x w)) (by
    intro w h
    exact Finsupp.mem_support_iff.mpr (fun e => h (by dsimp only; rw [e, map_zero])))
  map_add' x y := by
    apply Finsupp.ext
    intro w
    exact map_add (F w) (x w) (y w)
  map_smul' a x := by
    apply Finsupp.ext
    intro w
    exact map_smul (F w) a (x w)

def d : Forms k n →ₗ[k] Forms k n := blocks k (wedgeD k)

theorem d_apply (x : Forms k n) (w : W n) : d k x w = wedgeD k w (x w) := rfl

theorem d_sq (x : Forms k n) : d k (d k x) = 0 :=
  Finsupp.ext fun w => wedgeD_sq k w (x w)

theorem d_degree {x : Forms k n} (hx : Degree k p x) : Degree k (p+1) (d k x) :=
  fun w => left_grade k (symbol k w) (hx w)

theorem d_constant (x : E k n) : d k (Finsupp.single 0 x) = 0 := by
  apply Finsupp.ext
  intro w
  by_cases h : w = 0
  · subst w
    exact wedgeD_zero k _
  · rw [d_apply, Finsupp.single_eq_of_ne (Ne.symm h), map_zero, Finsupp.zero_apply]

def homotopy : Forms k n →ₗ[k] Forms k n :=
  blocks k fun w => interior k (dualWeight k w)

theorem homotopy_degree {x : Forms k n} (hx : Degree k p x) :
    Degree k p.pred (homotopy k x) :=
  fun w => (interior_grade k (dualWeight k w) (hx w)).1

theorem homotopy_zero {x : Forms k n} (hx : Degree k 0 x) : homotopy k x = 0 :=
  Finsupp.ext fun w => (interior_grade k (dualWeight k w) (hx w)).2 rfl

theorem retract [CharZero k] (x : Forms k n) :
    homotopy k (d k x) + d k (homotopy k x) = x - Finsupp.single 0 (x 0) := by
  apply Finsupp.ext
  intro w
  rw [Finsupp.add_apply, Finsupp.sub_apply]
  by_cases h : w = 0
  · subst w
    change interior k _ (wedgeD k 0 (x 0)) + wedgeD k 0 _ = _
    rw [wedgeD_zero, map_zero, wedgeD_zero, Finsupp.single_eq_same, sub_self, add_zero]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), sub_zero]
    exact contraction k w h (x w)

theorem exact_iff [CharZero k] {x : Forms k n} (hx : Degree k (p+1) x) (hc : d k x = 0) :
    (∃ y, Degree k p y ∧ d k y = x) ↔ x 0 = 0 := by
  constructor
  · rintro ⟨y, _, rfl⟩
    exact wedgeD_zero k _
  · intro h
    refine ⟨homotopy k x, homotopy_degree k hx, ?_⟩
    simpa only [hc, map_zero, zero_add, h, Finsupp.single_zero, sub_zero] using retract k x

def ofFunction (f : R k n) : Forms k n :=
  Finsupp.mapRange (algebraMap k (E k n)) (map_zero _) f

def ofOne (ω : Ω[R k n⁄k]) : Forms k n := by
  classical
  exact Finsupp.onFinset (Finset.univ.biUnion fun i => (coords k ω i).support)
    (fun w => ι k (fun i => coords k ω i w)) (by
      intro w hw
      by_contra he
      apply hw
      have h : (fun i => coords k ω i w) = 0 := by
        funext i
        by_contra hi
        exact he (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hi⟩)
      dsimp only
      rw [h, map_zero])

theorem ofOne_apply (ω : Ω[R k n⁄k]) (w : W n) :
    ofOne k ω w = ι k (fun i => coords k ω i w) := rfl

theorem ofOne_injective : Function.Injective (ofOne k (n := n)) := by
  intro ω η h
  apply (frame k).injective
  change coords k _ = coords k _
  funext i
  apply Finsupp.ext
  intro w
  have e := DFunLike.congr_fun h w
  rw [ofOne_apply, ofOne_apply, ι_inj] at e
  exact congrFun e i

theorem ofOne_degree (ω : Ω[R k n⁄k]) : Degree k 1 (ofOne k ω) := by
  intro w
  rw [exteriorPower, pow_one, ofOne_apply]
  exact LinearMap.mem_range_self _ _

theorem ofOne_surjective {x : Forms k n} (hx : Degree k 1 x) : ∃ ω, ofOne k ω = x := by
  let a (i : Fin n) : R k n := Finsupp.mapRange (fun y : E k n => ιInv y i)
    (by dsimp only; rw [map_zero]; rfl) x
  refine ⟨assemble k a, ?_⟩
  apply Finsupp.ext
  intro w
  rw [ofOne_apply, coords_assemble]
  change ι k (ιInv (x w)) = x w
  have h := hx w
  rw [exteriorPower, pow_one] at h
  obtain ⟨v, hv⟩ := h
  rw [← hv, ι_leftInverse]

theorem d_function (f : R k n) : d k (ofFunction k f) = ofOne k (D k (R k n) f) := by
  apply Finsupp.ext
  intro w
  rw [ofOne_apply]
  change ι k (symbol k w) * algebraMap k (E k n) (f w) = _
  rw [← Algebra.commutes, ← Algebra.smul_def, ← map_smul]
  congr 1
  funext i
  rw [coords_D, euler_coeff, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem exterior_sign (v : Fin n → k) {x : E k n} (hx : x ∈ ⋀[k]^p (Fin n → k)) :
    ι k v * x = (-1 : k)^p • (x * ι k v) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [pow_zero, one_smul, Algebra.commutes]
  | add x y p hx hy ix iy => rw [mul_add, add_mul, smul_add, ix, iy]
  | mem_mul m hm p x hx ih =>
    obtain ⟨u, rfl⟩ := hm
    have h : ι k v * ι k u = -(ι k u * ι k v) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap v u)
    rw [← mul_assoc, h, neg_mul, mul_assoc, ih, mul_smul_comm, pow_succ, mul_neg_one,
      neg_smul, mul_assoc]

/-- Graded Leibniz rule on homogeneous Laurent monomials, whose weights add. -/
theorem wedgeD_leibniz (w v : W n) {x : E k n} (hx : x ∈ ⋀[k]^p (Fin n → k)) (y : E k n) :
    wedgeD k (w + v) (x * y) =
      wedgeD k w x * y + (-1 : k)^p • (x * wedgeD k v y) := by
  have h : symbol k (w + v) = symbol k w + symbol k v := by ext; simp [symbol]
  rw [wedgeD_apply, wedgeD_apply, wedgeD_apply, h, map_add, add_mul, ← mul_assoc,
    ← mul_assoc, exterior_sign k (symbol k v) hx, smul_mul_assoc, mul_assoc (x : E k n)]

theorem ofOne_constant (ω : Ω[R k n⁄k]) (v : Fin n → k)
    (h : ∀ i, coords k ω i = algebraMap k (R k n) (v i)) :
    ofOne k ω = Finsupp.single 0 (ι k v) := by
  apply Finsupp.ext
  intro w
  rw [ofOne_apply]
  simp_rw [h]
  change ι k (fun i => Finsupp.single (0 : W n) (v i) w) = _
  by_cases e : (0 : W n) = w
  · subst w; simp
  · simp [Finsupp.single_eq_of_ne e]; rfl

theorem ofOne_log (w : W n) :
    ofOne k (logWeight k w) = Finsupp.single 0 (ι k (symbol k w)) := by
  apply ofOne_constant
  intro i
  rw [coords_log, symbol, map_intCast]

theorem ofOne_embed (ω : GLCTorusAtlas.Form k n 1) :
    ofOne k (embed k ω) =
      Finsupp.single 0 (ι k fun i => GLCTorusAtlas.readOne ω (Pi.basisFun k (Fin n) i)) :=
  ofOne_constant k _ _ (coords_embed k ω)

/-- Every constant logarithmic covector occurs in the invariant row. -/
def covector (v : Fin n → k) : GLCTorusAtlas.Form k n 1 :=
  AlternatingMap.ofSubsingleton k (Fin n → k) k (0 : Fin 1)
    (∑ i, v i • (LinearMap.proj i : (Fin n → k) →ₗ[k] k))

theorem ofOne_covector (v : Fin n → k) :
    ofOne k (embed k (covector k v)) = Finsupp.single 0 (ι k v) := by
  rw [ofOne_embed]
  congr 2
  funext i
  change (∑ j, v j • (LinearMap.proj j : (Fin n → k) →ₗ[k] k))
    (Pi.basisFun k (Fin n) i) = v i
  simp [LinearMap.sum_apply, Pi.basisFun_apply, Pi.single_apply]

/-- The unique invariant one-form representing a closed class. -/
theorem representative [CharZero k] (ω : Ω[R k n⁄k]) (hc : d k (ofOne k ω) = 0) :
    ∃! η : GLCTorusAtlas.Form k n 1,
      ∃ y, Degree k 0 y ∧ d k y = ofOne k ω - ofOne k (embed k η) := by
  let v := fun i => coords k ω i 0
  refine ⟨covector k v, ?_, ?_⟩
  · refine ⟨homotopy k (ofOne k ω), homotopy_degree k (ofOne_degree k ω), ?_⟩
    rw [ofOne_covector]
    simpa only [hc, map_zero, zero_add] using retract k (ofOne k ω)
  · rintro η ⟨y, _, hy⟩
    have e : ofOne k ω 0 = ofOne k (embed k η) 0 := by
      apply sub_eq_zero.mp
      rw [← Finsupp.sub_apply, ← hy, d_apply, wedgeD_zero]
    apply embed_injective k
    apply ofOne_injective k
    rw [ofOne_covector]
    rw [ofOne_embed, Finsupp.single_eq_same, ofOne_apply] at e
    rw [ofOne_embed, ← e]

theorem ofFunction_degree (f : R k n) : Degree k 0 (ofFunction k f) := by
  intro w
  rw [exteriorPower, pow_zero]
  exact Submodule.algebraMap_mem (f w)

theorem ofFunction_surjective {x : Forms k n} (hx : Degree k 0 x) :
    ∃ f, ofFunction k f = x := by
  refine ⟨Finsupp.mapRange algebraMapInv (map_zero _) x, ?_⟩
  apply Finsupp.ext
  intro w
  change algebraMap k (E k n) (algebraMapInv (x w)) = x w
  have h := hx w
  rw [exteriorPower, pow_zero, Submodule.mem_one] at h
  obtain ⟨r, hr⟩ := h
  rw [← hr, algebraMap_leftInverse]

theorem ofOne_sub (ω η : Ω[R k n⁄k]) : ofOne k (ω - η) = ofOne k ω - ofOne k η := by
  apply Finsupp.ext
  intro w
  rw [Finsupp.sub_apply, ofOne_apply, ofOne_apply, ofOne_apply, ← map_sub]
  rw [map_sub (coords k)]
  congr 1

/-- The boundary can be taken under the actual universal derivation. -/
theorem representative_D [CharZero k] (ω : Ω[R k n⁄k]) (hc : d k (ofOne k ω) = 0) :
    ∃! η : GLCTorusAtlas.Form k n 1,
      ∃ f : R k n, D k (R k n) f = ω - embed k η := by
  obtain ⟨η, ⟨x, hx, e⟩, unique⟩ := representative k ω hc
  obtain ⟨f, rfl⟩ := ofFunction_surjective k hx
  refine ⟨η, ⟨f, ?_⟩, ?_⟩
  · apply ofOne_injective k
    rw [← d_function, ofOne_sub, e]
  · rintro η' ⟨g, hg⟩
    apply unique
    exact ⟨_, ofFunction_degree k g, by rw [d_function, hg, ofOne_sub]⟩

end
end GLCTorusFrame
