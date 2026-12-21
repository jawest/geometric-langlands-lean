import GLCTorusRegularCoordinates
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! A projective resolution of a quotient by a regular scalar via an explicit
homological cone. All signs are fixed in the low and high differential formulas. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Pointwise ZeroObject TensorProduct

namespace GLCRegularQuotientResolution
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R : Type u} [CommRing R]
variable {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (r : R)

abbrev X (n : ℕ) := P.complex.X n
abbrev d (n : ℕ) : X P (n+1) →ₗ[R] X P n := (P.complex.d (n+1) n).hom
abbrev aug : X P 0 →ₗ[R] M := (P.π.f 0).hom

theorem d_d (n : ℕ) (x : X P (n+2)) : d P n (d P (n+1) x) = 0 := by
  have e := P.complex.d_comp_d (n+2) (n+1) n
  exact congrArg (fun f : X P (n+2) ⟶ X P n => f x) e

theorem aug_d (x : X P 1) : aug P (d P 0 x) = 0 := by
  exact congrArg (fun f : X P 1 ⟶ M => f x) P.complex_d_comp_π_f_zero

theorem aug_surj : Function.Surjective (aug P) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem exact_aug : Function.Exact (d P 0) (aug P) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (ShortComplex.mk _ _ P.complex_d_comp_π_f_zero)).1
      (ShortComplex.exact_of_g_is_cokernel _ P.isColimitCokernelCofork)

theorem exact_d (n : ℕ) : Function.Exact (d P (n+1)) (d P n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (P.exact_succ n)

/-- Product of two projective modules, using the two lifting properties. -/
theorem product_projective (A B : ModuleCat.{u} R) [Projective A] [Projective B] :
    Projective (ModuleCat.of R (A × B)) := by
  letI : Module.Projective R A := IsProjective.iff_projective.mpr inferInstance
  letI : Module.Projective R B := IsProjective.iff_projective.mpr inferInstance
  apply IsProjective.iff_projective.mp
  apply Module.Projective.of_lifting_property
  intro E F _ _ _ _ f g hs
  obtain ⟨a,ha⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inl R A B)) hs
  obtain ⟨b,hb⟩ := Module.projective_lifting_property f (g.comp (LinearMap.inr R A B)) hs
  refine ⟨a.coprod b, ?_⟩
  apply LinearMap.ext
  rintro ⟨x,y⟩
  have ea := LinearMap.congr_fun ha x
  have eb := LinearMap.congr_fun hb y
  change f (a x) = g (x,0) at ea
  change f (b y) = g (0,y) at eb
  change f (a x + b y) = g (x,y)
  rw [map_add, ea, eb, ← map_add]
  simp

/-- The positive cone terms are the product of consecutive projective terms. -/
def terms : ℕ → ModuleCat.{u} R
  | 0 => X P 0
  | n+1 => ModuleCat.of R (X P (n+1) × X P n)

def firstArrow : X P 1 × X P 0 →ₗ[R] X P 0 :=
  (d P 0).coprod (r • LinearMap.id)

def upperArrow (n : ℕ) : X P (n+2) × X P (n+1) →ₗ[R] X P (n+1) × X P n :=
  ((d P (n+1)).comp (LinearMap.fst R _ _) + r • LinearMap.snd R _ _).prod
    (-(d P n).comp (LinearMap.snd R _ _))

theorem firstArrow_apply (x : X P 1) (y : X P 0) :
    firstArrow P r (x,y) = d P 0 x + r • y := rfl

theorem upperArrow_apply (n : ℕ) (x : X P (n+2)) (y : X P (n+1)) :
    upperArrow P r n (x,y) = (d P (n+1) x + r • y, -d P n y) := rfl

def arrow : ∀ n : ℕ, terms P (n+1) ⟶ terms P n
  | 0 => ModuleCat.ofHom (firstArrow P r)
  | n+1 => ModuleCat.ofHom (upperArrow P r n)

theorem arrow_square (n : ℕ) : arrow P r (n+1) ≫ arrow P r n = 0 := by
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change firstArrow P r (upperArrow P r 0 (x,y)) = 0
    rw [upperArrow_apply, firstArrow_apply, map_add, map_smul, d_d, zero_add, smul_neg, add_neg_cancel]
  | succ n =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change upperArrow P r n (upperArrow P r (n+1) (x,y)) = 0
    rw [upperArrow_apply, upperArrow_apply, map_add, map_smul, d_d, zero_add, smul_neg, add_neg_cancel,
      map_neg, d_d, neg_zero, neg_zero]
    rfl

def complex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (terms P) (arrow P r) (arrow_square P r)

theorem differential (n : ℕ) : (complex P r).d (n+1) n = arrow P r n :=
  ChainComplex.of_d _ _ _ n

theorem exact_upper (n : ℕ) : Function.Exact (upperArrow P r (n+1)) (upperArrow P r n) := by
  rintro ⟨x,y⟩
  constructor
  · intro h
    have hy : d P n y = 0 := by
      have e := congrArg Prod.snd h
      change -d P n y = 0 at e
      exact neg_eq_zero.mp e
    obtain ⟨b,hb⟩ := (exact_d P n y).1 hy
    have hx : d P (n+1) x + r • y = 0 := congrArg Prod.fst h
    have hc : d P (n+1) (x+r • b) = 0 := by rw [map_add, map_smul, hb, hx]
    obtain ⟨a,ha⟩ := (exact_d P (n+1) _).1 hc
    refine ⟨(a,-b), ?_⟩
    rw [upperArrow_apply, ha, smul_neg, map_neg, hb, neg_neg, add_neg_cancel_right]
  · rintro ⟨⟨a,b⟩,e⟩
    rw [← e, upperArrow_apply, upperArrow_apply, map_add, map_smul, d_d, zero_add,
      smul_neg, add_neg_cancel, map_neg, d_d, neg_zero, neg_zero]
    rfl

theorem exact_first (hr : IsSMulRegular M r) :
    Function.Exact (upperArrow P r 0) (firstArrow P r) := by
  rintro ⟨x,y⟩
  constructor
  · intro h
    change d P 0 x + r • y = 0 at h
    have hy : aug P y = 0 := by
      apply hr
      have e := congrArg (aug P) h
      rw [map_add, aug_d, zero_add, map_smul, map_zero] at e
      simpa only [smul_zero] using e
    obtain ⟨b,hb⟩ := (exact_aug P y).1 hy
    have hc : d P 0 (x+r • b) = 0 := by rw [map_add, map_smul, hb, h]
    obtain ⟨a,ha⟩ := (exact_d P 0 _).1 hc
    refine ⟨(a,-b), ?_⟩
    rw [upperArrow_apply, ha, smul_neg, map_neg, hb, neg_neg, add_neg_cancel_right]
  · rintro ⟨⟨a,b⟩,e⟩
    rw [← e, upperArrow_apply, firstArrow_apply, map_add, map_smul, d_d, zero_add,
      smul_neg, add_neg_cancel]

def augQuot : X P 0 →ₗ[R] QuotSMulTop r M :=
  (Submodule.mkQ (r • (⊤ : Submodule R M))).comp (aug P)

theorem augQuot_surj : Function.Surjective (augQuot P r) :=
  (Submodule.mkQ_surjective _).comp (aug_surj P)

theorem exact_zero : Function.Exact (firstArrow P r) (augQuot P r) := by
  intro x
  constructor
  · intro h
    have hm : aug P x ∈ r • (⊤ : Submodule R M) :=
      (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨z,_,hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm
    obtain ⟨b,hb⟩ := aug_surj P z
    have hc : aug P (x-r • b) = 0 := by rw [map_sub, map_smul, hb, hz, sub_self]
    obtain ⟨a,ha⟩ := (exact_aug P _).1 hc
    refine ⟨(a,b), ?_⟩
    rw [firstArrow_apply, ha, sub_add_cancel]
  · rintro ⟨⟨a,b⟩,e⟩
    rw [← e]
    apply (Submodule.Quotient.mk_eq_zero _).2
    change aug P (d P 0 a + r • b) ∈ r • (⊤ : Submodule R M)
    rw [map_add, aug_d, zero_add, map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- An actual projective resolution of the regular quotient, not just a
complex with a candidate differential. -/
def resolution (hr : IsSMulRegular M r) : ProjectiveResolution (ModuleCat.of R (QuotSMulTop r M)) where
  complex := complex P r
  projective := by
    rintro (_|n)
    · exact P.projective 0
    · exact product_projective (X P (n+1)) (X P n)
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (augQuot P r), by
    rw [differential]
    apply ModuleCat.hom_ext
    exact LinearMap.ext (exact_zero P r).apply_apply_eq_zero⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr (augQuot_surj P r)⟩
      apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      change Function.Exact ((complex P r).d 1 0).hom (augQuot P r)
      rw [differential]
      exact exact_zero P r
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
        apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        cases n with
        | zero => exact exact_first P r hr
        | succ n =>
          change Function.Exact ((complex P r).d (n+3) (n+2)) ((complex P r).d (n+2) (n+1))
          rw [differential P r (n+2), differential P r (n+1)]
          exact exact_upper P r n
      · apply ChainComplex.exactAt_succ_single_obj⟩

/-- The new positive resolution term is zero when both old consecutive terms are zero. -/
theorem term_isZero (n : ℕ) (h₁ : IsZero (X P (n+1))) (h₂ : IsZero (X P n)) :
    IsZero ((complex P r).X (n+1)) := by
  have z₁ : ∀ x : X P (n+1), x = 0 := fun x =>
    congrArg (fun f : X P (n+1) ⟶ X P (n+1) => f x) (h₁.eq_of_src (𝟙 _) 0)
  have z₂ : ∀ x : X P n, x = 0 := fun x =>
    congrArg (fun f : X P n ⟶ X P n => f x) (h₂.eq_of_src (𝟙 _) 0)
  refine ⟨fun Y => ⟨⟨0⟩, fun f => ?_⟩, fun Y => ⟨⟨0⟩, fun f => ?_⟩⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f (x : X P (n+1) × X P n) = 0
    have e : x = 0 := Prod.ext (z₁ x.1) (z₂ x.2)
    rw [e,map_zero]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact Prod.ext (z₁ (f y).1) (z₂ (f y).2)

theorem resolution_length_bound (hr : IsSMulRegular M r) (N : ℕ)
    (h : ∀ i > N, IsZero (P.complex.X i)) :
    ∀ i > N+1, IsZero ((resolution P r hr).complex.X i) := by
  rintro (_|i) hi
  · omega
  · exact term_isZero P r i (h _ (by omega)) (h _ (by omega))

/-- Regularity is not merely a sufficient condition: exactness of the first
cone window forces it by lifting an element annihilated by r. -/
theorem regular_of_exact_first
    (h : Function.Exact (upperArrow P r 0) (firstArrow P r)) : IsSMulRegular M r := by
  apply (isSMulRegular_iff_smul_eq_zero_imp_eq_zero _ _).2
  intro m hm
  obtain ⟨y,hy⟩ := aug_surj P m
  have e : aug P (-(r • y)) = 0 := by rw [map_neg,map_smul,hy,hm,neg_zero]
  obtain ⟨x,hx⟩ := (exact_aug P _).1 e
  have hz : firstArrow P r (x,y) = 0 := by rw [firstArrow_apply,hx,neg_add_cancel]
  obtain ⟨⟨a,b⟩,hab⟩ := (h (x,y)).1 hz
  have e' := congrArg Prod.snd hab
  change -d P 0 b = y at e'
  rw [← hy, ← e', map_neg, aug_d, neg_zero]

theorem exact_first_iff : Function.Exact (upperArrow P r 0) (firstArrow P r) ↔ IsSMulRegular M r :=
  ⟨regular_of_exact_first P r, exact_first P r⟩

/-- Actual higher Tor vanishes if the input resolution has a finite length bound. -/
theorem tor_length_bound (hr : IsSMulRegular M r) (N : ℕ)
    (h : ∀ i > N, IsZero (P.complex.X i)) (A : ModuleCat.{u} R) (i : ℕ) (hi : N+1 < i) :
    IsZero (((Tor (ModuleCat.{u} R) i).obj A).obj (ModuleCat.of R (QuotSMulTop r M))) := by
  let Q := resolution P r hr
  let F := (tensoringLeft (ModuleCat.{u} R)).obj A
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  have hz : IsZero (K.X i) := F.map_isZero (resolution_length_bound P r hr N h i hi)
  have he : IsZero (K.homology i) := by
    apply (K.exactAt_iff_isZero_homology i).1
    apply (HomologicalComplex.exactAt_iff K i).2
    exact ShortComplex.exact_of_isZero_X₂ _ hz
  exact he.of_iso (Q.isoLeftDerivedObj F i)

section Reduced
variable (A : ModuleCat.{u} R)
abbrev F := (tensoringLeft (ModuleCat.{u} R)).obj A

/-- Tensoring a positive cone term splits into the two actual old terms. -/
def termTensorIso (n : ℕ) :
    (F A).obj (terms P (n+1)) ≅ ModuleCat.of R
      ((A ⊗[R] X P (n+1)) × (A ⊗[R] X P n)) :=
  (TensorProduct.prodRight R R A (X P (n+1)) (X P n)).toModuleIso

theorem old_reduced_pure (n : ℕ)
    (h : (F A).map (P.complex.d (n+1) n) = 0) (a : A) (x : X P (n+1)) :
    a ⊗ₜ[R] d P n x = 0 := by
  have e := congrArg (fun f : (F A).obj (X P (n+1)) ⟶ (F A).obj (X P n) =>
    f (a ⊗ₜ[R] x)) h
  change (A ◁ P.complex.d (n+1) n) (a ⊗ₜ[R] x) = 0 at e
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at e
  exact e

/-- If r annihilates the coefficient module and the previous reduced
differential was zero, then the new actual reduced cone differential is zero. -/
theorem reduced_zero (hA : ∀ a : A, r • a = 0)
    (hP : ∀ n, (F A).map (P.complex.d (n+1) n) = 0) (n : ℕ) :
    (F A).map ((complex P r).d (n+1) n) = 0 := by
  rw [differential]
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a p
    rcases p with ⟨x,y⟩
    change (A ◁ ModuleCat.ofHom (firstArrow P r)) (a ⊗ₜ[R] (x,y)) = 0
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change a ⊗ₜ[R] firstArrow P r (x,y) = 0
    rw [firstArrow_apply, TensorProduct.tmul_add,
      old_reduced_pure P A 0 (hP 0), ← TensorProduct.smul_tmul, hA, TensorProduct.zero_tmul, add_zero]
  | succ n =>
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a p
    rcases p with ⟨x,y⟩
    change (A ◁ ModuleCat.ofHom (upperArrow P r n)) (a ⊗ₜ[R] (x,y)) = 0
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change a ⊗ₜ[R] upperArrow P r n (x,y) = 0
    rw [upperArrow_apply]
    apply (TensorProduct.prodRight R R A (X P (n+1)) (X P n)).injective
    rw [TensorProduct.prodRight_tmul, map_zero]
    apply Prod.ext
    · change a ⊗ₜ[R] (d P (n+1) x + r • y) = 0
      rw [TensorProduct.tmul_add, old_reduced_pure P A _ (hP _),
        ← TensorProduct.smul_tmul,hA,TensorProduct.zero_tmul,add_zero]
    · change a ⊗ₜ[R] (-d P n y) = 0
      rw [TensorProduct.tmul_neg, old_reduced_pure P A _ (hP _), neg_zero]

/-- All actual Tor groups of the new quotient are its reduced terms, whenever
the old differentials vanish and r kills the coefficients. -/
def torTerms (hr : IsSMulRegular M r) (hA : ∀ a : A, r • a = 0)
    (hP : ∀ n, (F A).map (P.complex.d (n+1) n) = 0) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj A).obj (ModuleCat.of R (QuotSMulTop r M)) ≅
      (F A).obj (terms P n) := by
  let Q := resolution P r hr
  let K := ((F A).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  have hf : ∀ i, K.d (i+1) i = 0 := reduced_zero P r A hA hP
  refine Q.isoLeftDerivedObj (F A) n ≪≫ ?_
  cases n with
  | zero =>
    refine K.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫ ?_
    exact (ShortComplex.LeftHomologyData.ofZeros (K.sc' 1 0 0) (hf 0) (K.shape _ _ (by simp))).homologyIso
  | succ n =>
    exact K.homologyIsoSc' (n+2) (n+1) n (by simp) (by simp) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros (K.sc' (n+2) (n+1) n) (hf _) (hf _)).homologyIso

def torPositiveTerms (hr : IsSMulRegular M r) (hA : ∀ a : A, r • a = 0)
    (hP : ∀ n, (F A).map (P.complex.d (n+1) n) = 0) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n+1)).obj A).obj (ModuleCat.of R (QuotSMulTop r M)) ≅
      ModuleCat.of R ((A ⊗[R] X P (n+1)) × (A ⊗[R] X P n)) :=
  torTerms P r A hr hA hP (n+1) ≪≫ termTensorIso P A n

end Reduced

section Controls
open GLCTorusFrame GLCTorusConormal GLCTorusTwoResolution
open GLCIdealResolution

/-- Even a nonzero ring element cannot be treated as regular on a module it annihilates. -/
theorem torus_residue_nonregular :
    ¬ Function.Exact
      (upperArrow (quotientResolution (I ℚ) (idealResolution ℚ)) (U ℚ) 0)
      (firstArrow (quotientResolution (I ℚ) (idealResolution ℚ)) (U ℚ)) := by
  intro h
  have hreg := regular_of_exact_first _ _ h
  have e : (U ℚ) • (1 : A ℚ ⧸ I ℚ) = 0 := by
    change Ideal.Quotient.mk (I ℚ) (U ℚ) * 1 = 0
    rw [mul_one, (Ideal.Quotient.eq_zero_iff_mem).2 (U_mem ℚ)]
  have z := (isSMulRegular_iff_smul_eq_zero_imp_eq_zero _ _).1 hreg 1 e
  exact residue_nonzero ℚ z

open scoped Polynomial in
theorem polynomial_quotient_tor_higher (N : ℕ) :
    IsZero (((Tor (ModuleCat.{0} ℚ[X]) (N+2)).obj
      (ModuleCat.of ℚ[X] (ℚ[X] ⧸ (Ideal.span {Polynomial.X} : Ideal ℚ[X])))).obj
      (ModuleCat.of ℚ[X] (QuotSMulTop (Polynomial.X : ℚ[X]) ℚ[X]))) := by
  letI : Projective (ModuleCat.of ℚ[X] ℚ[X]) := IsProjective.iff_projective.mp inferInstance
  let P₀ := ProjectiveResolution.self (ModuleCat.of ℚ[X] ℚ[X])
  have hr : IsSMulRegular ℚ[X] (Polynomial.X : ℚ[X]) := by
    change Function.Injective (fun x : ℚ[X] => Polynomial.X * x)
    exact mul_right_injective₀ Polynomial.X_ne_zero
  have h : ∀ i > 0, IsZero (P₀.complex.X i) := by
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
  exact tor_length_bound P₀ Polynomial.X hr 0 h _ _ (by omega)

end Controls

end
end GLCRegularQuotientResolution
