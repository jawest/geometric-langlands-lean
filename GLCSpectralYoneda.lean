import GLCSpectralDilation

/-!
# Even Yoneda classes of the exterior augmentation

An even endomorphism cycle of the resolution is already determined by
its composite with the augmentation. In particular the powers of the
degree-two shift give canonical representatives for the quotient.
-/

open DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
variable {k : Type u} [Field k] {m n : ℕ}

theorem even_sign (k : Type u) [Field k] (n : ℕ) : sign k (2*n) = 1 := by
  rw [sign, zpow_mul]
  norm_num

theorem iterate_apply (k : Type u) [Field k] (n : ℕ) (x : P k) (i : ℕ) :
    (step k ^ n) x i = x (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, step_apply, ih, Nat.succ_add, Nat.add_succ]

theorem iterate_cycle (k : Type u) [Field k] (n : ℕ) :
    step k ^ n ∈ cycles k (2*n) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j x hx i
    rw [iterate_apply, show j+2*(n : ℤ)+2*i = j+2*((i+n : ℕ) : ℤ) by omega]
    exact hx _
  · intro x
    rw [even_sign, one_smul]
    apply Finsupp.ext
    intro i
    rw [iterate_apply, Finsupp.smul_apply, Finsupp.smul_apply, iterate_apply]
  · rw [delta, even_sign, one_smul]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero]
    apply Finsupp.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, d_apply, iterate_apply, iterate_apply,
      d_apply, Nat.succ_add, Nat.add_succ]

def iterateCycle (n : ℕ) (a : k) : cycles k (2*n) :=
  a • (⟨_, iterate_cycle k n⟩ : cycles k (2*n))

def readCycle (n : ℕ) (f : cycles k (2*n)) : toBase k (2*n) :=
  ⟨(proj k).comp f.val, fun j x hx h =>
    (projection k).2.2 _ h _ (f.property.1.1 j x hx), fun a x => by
      have e : a • x = a.fst • x + a.snd • ((ε : k[ε]) • x) := by
        conv_lhs => rw [(coordinates k a a.fst a.snd).mpr ⟨rfl,rfl⟩]
        rw [add_smul, smul_assoc, smul_assoc, one_smul]
      rw [LinearMap.comp_apply, e, map_add, map_smul, map_smul, f.property.1.2]
      simp [proj, coeff_aug, aug_fst]⟩

theorem read_iterate (n : ℕ) (a : k) (x : P k) :
    (readCycle n (iterateCycle n a)).val x = a * coeff k n x := by
  change proj k (a • (step k ^ n) x) = _
  rw [map_smul, smul_eq_mul]
  change a * ((step k ^ n) x 0).fst = _
  rw [iterate_apply, zero_add]
  rfl

private theorem even_vanish (n : ℕ) (f : cycles k (2*n))
    (h : ∀ x, proj k (f.val x) = 0) : f.val = 0 := by
  have vanish (i : ℕ) (hd : d k (f.val (gen k i)) = 0) : f.val (gen k i) = 0 := by
    have hx := f.property.1.1 _ _ (gen_degree k i)
    obtain ⟨y, _, hy⟩ := (exact_iff k _ _ hx).mp ⟨hd, h _⟩
    apply Finsupp.ext
    intro r
    apply TrivSqZeroExt.ext
    · rw [← hy, d_apply]
      simp
    · exact (hx r).2 (by omega)
  have comm (x : P k) : d k (f.val x) = f.val (d k x) := by
    have e := f.property.2
    have ex := DFunLike.congr_fun e x
    rw [delta, even_sign, one_smul, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at ex
    exact ex
  apply signed_ext (resolved k).M (i := 2*n) f.property.1
    (show (0 : P k →ₗ[k] P k) ∈ cochain k (2*n) from Submodule.zero_mem _)
  intro i
  change f.val (gen k i) = 0
  induction i with
  | zero => exact vanish 0 (by rw [comm, (d_gen k).1, map_zero])
  | succ i ih => exact vanish _ (by rw [comm, (d_gen k).2, f.property.1.2, ih, smul_zero, smul_zero])

theorem read_injective (k : Type u) [Field k] (n : ℕ) : Function.Injective (readCycle (k := k) n) := by
  intro f g h
  apply Subtype.ext
  have he (x : P k) : proj k (f.val x) = proj k (g.val x) :=
    DFunLike.congr_fun (congrArg Subtype.val h) x
  have hz := even_vanish n (f + (-1 : k) • g) (by
    intro x
    change proj k (f.val x + (-1 : k) • g.val x) = 0
    rw [map_add, map_smul, he, neg_smul, one_smul, add_neg_cancel])
  apply LinearMap.ext
  intro x
  have e := DFunLike.congr_fun hz x
  change f.val x + (-1 : k) • g.val x = 0 at e
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at e
  exact e

theorem cycle_normal (n : ℕ) (f : cycles k (2*n)) :
    iterateCycle n (evenHom k n (readCycle n f)) = f := by
  apply read_injective k n
  apply (evenHom k n).injective
  change (readCycle n _).val (gen k n) = _
  rw [read_iterate, coeff_gen, mul_one]

/-- Projection kills every signed boundary, so it reads the actual quotient. -/
def readClass (n : ℕ) : H k (2*n) → toBase k (2*n) :=
  Quotient.lift (readCycle n) (by
    rintro f g ⟨s, hs⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change proj k (f.val x) = proj k (g.val x)
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply, ← hs]
    exact proj_kills k _ s x)

def yonedaCoord (k : Type u) [Field k] (n : ℕ) : H k (2*n) ≃ k where
  toFun x := evenHom k n (readClass n x)
  invFun a := cl k (iterateCycle n a)
  left_inv := by
    intro x
    refine Quotient.inductionOn x (fun f => ?_)
    exact congrArg (cl k) (cycle_normal n f)
  right_inv a := by
    change (readCycle n (iterateCycle n a)).val (gen k n) = a
    rw [read_iterate, coeff_gen, mul_one]

theorem coord_iterate (n : ℕ) (a : k) :
    yonedaCoord k n (cl k (iterateCycle n a)) = a :=
  (yonedaCoord k n).apply_symm_apply a

theorem class_injective (k : Type u) [Field k] (n : ℕ) :
    Function.Injective (cl k (i := 2*n)) :=
  fun _ _ h => read_injective k n (congrArg (readClass n) h)

def evenCompose (m n : ℕ) (f : cycles k (2*m)) (g : cycles k (2*n)) :
    cycles k (2*((m+n : ℕ) : ℤ)) :=
  ⟨f.val.comp g.val, by
    rw [Nat.cast_add, mul_add]
    refine ⟨comp_degree k f.property.1 g.property.1, ?_⟩
    rw [delta_comp, f.property.2, g.property.2]
    simp⟩

theorem compose_iterate (m n : ℕ) (a b : k) :
    evenCompose m n (iterateCycle m a) (iterateCycle n b) = iterateCycle (m+n) (a*b) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change a • (step k ^ m) (b • (step k ^ n) x) = (a*b) • (step k ^ (m+n)) x
  rw [map_smul, smul_smul, pow_add, Module.End.mul_apply]

/-- Composition on the actual quotients of signed cycles in all even degrees. -/
def yonedaMul (m n : ℕ) (x : H k (2*m)) (y : H k (2*n)) : H k (2*((m+n : ℕ) : ℤ)) :=
  Quotient.liftOn₂ x y (fun f g => cl k (evenCompose m n f g)) (by
    intro f g f' g' hf hg
    rw [class_injective k m (Quotient.sound hf), class_injective k n (Quotient.sound hg)])

theorem yonedaMul_coord (m n : ℕ) (x : H k (2*m)) (y : H k (2*n)) :
    yonedaCoord k (m+n) (yonedaMul m n x y) = yonedaCoord k m x * yonedaCoord k n y := by
  obtain ⟨a, rfl⟩ := (yonedaCoord k m).symm.surjective x
  obtain ⟨b, rfl⟩ := (yonedaCoord k n).symm.surjective y
  change yonedaCoord k (m+n) (cl k (evenCompose m n (iterateCycle m a) (iterateCycle n b))) = _
  rw [compose_iterate, coord_iterate, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem yonedaMul_product (x y : H k 2) : yonedaMul 1 1 x y = product k x y := by
  refine Quotient.inductionOn₂ x y (fun f g => ?_)
  rfl

/-- The map induced by restriction, computed using the augmentation
and the strict chain lift. -/
def restrictClass (t : k) (n : ℕ) (x : H k (2*n)) : H k (2*n) :=
  (yonedaCoord k n).symm (evenHom k n (restrictBase t (readClass n x)))

theorem restrict_coord (t : k) (n : ℕ) (x : H k (2*n)) :
    yonedaCoord k n (restrictClass t n x) = t^n * yonedaCoord k n x := by
  rw [restrictClass, Equiv.apply_symm_apply, restrictBase_scale t n, map_smul, smul_eq_mul]
  rfl

theorem restrict_iterate (t : k) (n : ℕ) (a : k) :
    restrictClass t n (cl k (iterateCycle n a)) = cl k (iterateCycle n (t^n * a)) := by
  apply (yonedaCoord k n).injective
  rw [restrict_coord, coord_iterate, coord_iterate]

/-- The signed chain lift also intertwines the cycle representatives
before projection. No inverse of the dilation is required. -/
theorem lift_intertwines (t : k) (n : ℕ) (f : cycles k (2*n)) (x : P k) :
    f.val (chainLift t x) = chainLift t (t^n • f.val x) := by
  rw [← cycle_normal n f]
  generalize evenHom k n (readCycle n f) = a
  change a • (step k ^ n) (chainLift t x) =
    chainLift t (t^n • a • (step k ^ n) x)
  rw [map_smul, map_smul, smul_comm (t^n) a]
  congr 1
  apply Finsupp.ext
  intro j
  rw [iterate_apply, chainLift_apply, Finsupp.smul_apply, chainLift_apply, iterate_apply,
    smul_smul, pow_add, mul_comm]

theorem restrict_cl (t : k) (n : ℕ) (f : cycles k (2*n)) :
    restrictClass t n (cl k f) = cl k (t^n • f) := by
  rw [← cycle_normal n f, restrict_iterate]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact (smul_smul (t^n) _ ((step k ^ n) x)).symm

theorem restrict_mul (t : k) (m n : ℕ) (x : H k (2*m)) (y : H k (2*n)) :
    restrictClass t (m+n) (yonedaMul m n x y) =
      yonedaMul m n (restrictClass t m x) (restrictClass t n y) := by
  apply (yonedaCoord k (m+n)).injective
  rw [restrict_coord, yonedaMul_coord, yonedaMul_coord, restrict_coord, restrict_coord,
    pow_add, mul_mul_mul_comm]

end
end GLCSpectral
