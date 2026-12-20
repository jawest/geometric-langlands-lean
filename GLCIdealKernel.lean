import GLCIdealMixed

/-! The full degree-one kernel description, without the assumption that the ideal kills the coefficients. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ZeroObject
namespace GLCIdealResolution.Kernel
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {R : Type u} [CommRing R]
variable (I : Ideal R) (P : ProjectiveResolution (ModuleCat.of R I))
variable (M : ModuleCat.{u} R)
open GLCIdealResolution.Mixed (coefficientTensor tensorResolution torObject tensor_in tensorCokernel
  tensorCokernelIso tensorCokernelIso_read)

abbrev inclusionTensor : (coefficientTensor M).obj (ModuleCat.of R I) ⟶
    (coefficientTensor M).obj (ModuleCat.of R R) :=
  (coefficientTensor M).map (ModuleCat.ofHom I.subtype)

def action : (coefficientTensor M).obj (ModuleCat.of R I) ⟶ M :=
  inclusionTensor I M ≫ (ρ_ M).hom

theorem action_pure (m : M) (i : I) :
    action I M (m ⊗ₜ[R] i) = (i : R) • m := by
  change (ρ_ M).hom ((M ◁ ModuleCat.ofHom I.subtype) (m ⊗ₜ[R] i)) = _
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  rfl

abbrev sc := (Mixed.tensorResolution I P M).sc' 2 1 0

theorem sc_in : (sc I P M).f = (coefficientTensor M).map (P.complex.d 1 0) := rfl

theorem sc_out : (sc I P M).g = (coefficientTensor M).map (P.π.f 0) ≫ inclusionTensor I M := by
  change (coefficientTensor M).map (P.π.f 0 ≫ ModuleCat.ofHom I.subtype) = _
  rw [Functor.map_comp]

theorem sc_p_zero : (sc I P M).f ≫ (coefficientTensor M).map (P.π.f 0) = 0 := by
  rw [sc_in, ← Functor.map_comp, P.complex_d_comp_π_f_zero, Functor.map_zero]

def scCokernel : IsColimit (CokernelCofork.ofπ ((coefficientTensor M).map (P.π.f 0))
    (sc_p_zero I P M)) := by
  change IsColimit (CokernelCofork.ofπ _ (sc_p_zero I P M))
  exact tensorCokernel I P M

theorem sc_desc :
    (scCokernel I P M).desc (CokernelCofork.ofπ (sc I P M).g (sc I P M).zero) =
      inclusionTensor I M := by
  apply Cofork.IsColimit.hom_ext (scCokernel I P M)
  rw [Cofork.IsColimit.π_desc]
  exact sc_out I P M

def scData : (sc I P M).RightHomologyData where
  Q := (coefficientTensor M).obj (ModuleCat.of R I)
  H := kernel (inclusionTensor I M)
  p := (coefficientTensor M).map (P.π.f 0)
  ι := kernel.ι _
  wp := sc_p_zero I P M
  hp := scCokernel I P M
  wι := by rw [sc_desc, kernel.condition]
  hι := by
    exact KernelFork.isLimitOfIsLimitOfIff' (kernelIsKernel (inclusionTensor I M)) _ (by intro W φ; rw [sc_desc])

/-- Actual Tor₁ is the kernel of M⊗I → M⊗R without any annihilation assumption. -/
def torKernel : torObject I M ≅ kernel (inclusionTensor I M) :=
  (quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) 1 ≪≫
    (Mixed.tensorResolution I P M).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (scData I P M).homologyIso

def torAction : torObject I M ≅ kernel (action I M) :=
  torKernel I P M ≪≫ kernel.mapIso _ _ (Iso.refl _) (ρ_ M) (by simp [action])

theorem data_g : (scData I P M).g' = inclusionTensor I M := sc_desc I P M

variable {M} {N : ModuleCat.{u} R} (f : M ⟶ N)

theorem inclusion_natural : inclusionTensor I M ≫ f ▷ ModuleCat.of R R =
      f ▷ ModuleCat.of R I ≫ inclusionTensor I N :=
  ((tensoringLeft (ModuleCat.{u} R)).map f).naturality (ModuleCat.ofHom I.subtype)

abbrev kernelMap : kernel (inclusionTensor I M) ⟶ kernel (inclusionTensor I N) :=
  kernel.map _ _ (f ▷ ModuleCat.of R I) (f ▷ ModuleCat.of R R) (inclusion_natural I f)

def coefficientMapData : ShortComplex.RightHomologyMapData (Mixed.mapSc I P f)
    (scData I P M) (scData I P N) where
  φQ := f ▷ ModuleCat.of R I
  φH := kernelMap I f
  commp := by
    change (coefficientTensor M).map (P.π.f 0) ≫ f ▷ ModuleCat.of R I =
      f ▷ P.complex.X 0 ≫ (coefficientTensor N).map (P.π.f 0)
    exact ((tensoringLeft (ModuleCat.{u} R)).map f).naturality _
  commg' := by
    rw [data_g, data_g]
    exact (inclusion_natural I f).symm
  commι := by exact kernel.lift_ι _ _ _

theorem torKernel_natural :
    ((Tor (ModuleCat.{u} R) 1).map f).app (ModuleCat.of R (R ⧸ I)) ≫ (torKernel I P N).hom =
      (torKernel I P M).hom ≫ kernelMap I f := by
  rw [Mixed.tor_map I P f]
  simp only [torKernel, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1).map (Mixed.mapComplex I P f)), Mixed.homology_sc_natural I P f]
  simp only [Category.assoc]
  rw [(coefficientMapData I P f).homologyMap_comm]
  rfl

theorem action_natural : action I M ≫ f = f ▷ ModuleCat.of R I ≫ action I N := by
  dsimp only [action]
  rw [Category.assoc, ← rightUnitor_naturality, ← Category.assoc]
  change (inclusionTensor I M ≫ f ▷ ModuleCat.of R R) ≫ (ρ_ N).hom = _
  rw [inclusion_natural, Category.assoc]

abbrev actionMap : kernel (action I M) ⟶ kernel (action I N) :=
  kernel.map _ _ (f ▷ ModuleCat.of R I) f (action_natural I f)

@[reassoc] theorem action_kernel_compare (M : ModuleCat.{u} R) :
    (kernel.mapIso (inclusionTensor I M) (action I M) (Iso.refl _) (ρ_ M) (by simp [action])).hom ≫
      kernel.ι (action I M) = kernel.ι (inclusionTensor I M) := by
  simp

theorem torAction_natural :
    ((Tor (ModuleCat.{u} R) 1).map f).app (ModuleCat.of R (R ⧸ I)) ≫ (torAction I P N).hom =
      (torAction I P M).hom ≫ actionMap I f := by
  apply (cancel_mono (kernel.ι (action I N))).1
  simp only [torAction, Iso.trans_hom, Category.assoc, action_kernel_compare, kernel.lift_ι]
  rw [← Category.assoc, torKernel_natural I P f]
  simp only [Category.assoc]
  rw [kernel.lift_ι, action_kernel_compare_assoc]

variable (M) in
def torZero : ((Tor (ModuleCat.{u} R) 0).obj M).obj (ModuleCat.of R (R ⧸ I)) ≅
    ModuleCat.of R (M ⧸ (I • ⊤ : Submodule R M)) := by
  letI : PreservesFiniteColimits (coefficientTensor M) :=
    inferInstanceAs (PreservesFiniteColimits (tensorLeft M))
  exact ((coefficientTensor M).leftDerivedZeroIsoSelf.app (ModuleCat.of R (R ⧸ I))) ≪≫
    (TensorProduct.tensorQuotEquivQuotSMul M I).toModuleIso

variable (M) in
def reduction : M ⟶ ModuleCat.of R (M ⧸ (I • ⊤ : Submodule R M)) :=
  ModuleCat.ofHom (I • ⊤ : Submodule R M).mkQ

variable (M) in
theorem reduction_square :
    (ρ_ M).hom ≫ reduction I M =
      (coefficientTensor M).map (ModuleCat.ofHom I.mkQ) ≫
        (TensorProduct.tensorQuotEquivQuotSMul M I).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m r
  change (I • ⊤ : Submodule R M).mkQ ((ρ_ M).hom (m ⊗ₜ[R] r)) =
    TensorProduct.tensorQuotEquivQuotSMul M I (m ⊗ₜ[R] Ideal.Quotient.mk I r)
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
    TensorProduct.tensorQuotEquivQuotSMul_tmul_mk]
  rfl

variable (M) in
theorem action_reduction_zero : action I M ≫ reduction I M = 0 := by
  rw [action, Category.assoc, reduction_square, ← Category.assoc, ← Functor.map_comp]
  change (coefficientTensor M).map ((idealSequence I).f ≫ (idealSequence I).g) ≫ _ = 0
  rw [(idealSequence I).zero, Functor.map_zero, zero_comp]

variable (M) in
theorem action_reduction_exact :
    (ShortComplex.mk (action I M) (reduction I M) (action_reduction_zero I M)).Exact := by
  letI : PreservesFiniteColimits (coefficientTensor M) :=
    inferInstanceAs (PreservesFiniteColimits (tensorLeft M))
  letI : Epi (idealSequence I).g := (ideal_shortExact I).epi_g
  have e : ((idealSequence I).map (coefficientTensor M)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.mapIsColimit _ (ideal_shortExact I).exact.gIsCokernel (coefficientTensor M))
  let j : (idealSequence I).map (coefficientTensor M) ≅
      ShortComplex.mk (action I M) (reduction I M) (action_reduction_zero I M) :=
    ShortComplex.isoMk (Iso.refl _) (ρ_ M)
      (TensorProduct.tensorQuotEquivQuotSMul M I).toModuleIso
      (by simp [action, inclusionTensor, idealSequence]) (by exact reduction_square I M)
  exact ShortComplex.exact_of_iso j e

variable (M) in
def torInclusion : torObject I M ⟶ (coefficientTensor M).obj (ModuleCat.of R I) :=
  (torAction I P M).hom ≫ kernel.ι (action I M)

variable (M) in
theorem torInclusion_exact : (ShortComplex.mk (torInclusion I P M) (action I M)
    (by simp [torInclusion])).Exact := by
  let j : ShortComplex.mk (kernel.ι (action I M)) (action I M) (kernel.condition _) ≅
      ShortComplex.mk (torInclusion I P M) (action I M) (by simp [torInclusion]) :=
    ShortComplex.isoMk (torAction I P M).symm (Iso.refl _) (Iso.refl _)
      (by simp [torInclusion]) (by simp)
  exact ShortComplex.exact_of_iso j (ShortComplex.exact_kernel _)

variable (M) in
instance torInclusion_mono : Mono (torInclusion I P M) := by
  dsimp only [torInclusion]
  infer_instance

variable (M) in
instance reduction_epi : Epi (reduction I M) :=
  (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)

variable (M) in
def torZeroMap : M ⟶ ((Tor (ModuleCat.{u} R) 0).obj M).obj (ModuleCat.of R (R ⧸ I)) :=
  reduction I M ≫ (torZero I M).inv

variable (M) in
instance torZeroMap_epi : Epi (torZeroMap I M) := by
  dsimp only [torZeroMap]
  infer_instance

variable (M) in
theorem action_torZero_exact :
    (ShortComplex.mk (action I M) (torZeroMap I M) (by
      rw [torZeroMap, ← Category.assoc, action_reduction_zero, zero_comp])).Exact := by
  let j : ShortComplex.mk (action I M) (reduction I M) (action_reduction_zero I M) ≅
      ShortComplex.mk (action I M) (torZeroMap I M) (by
        rw [torZeroMap, ← Category.assoc, action_reduction_zero, zero_comp]) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (torZero I M).symm (by simp) (by simp [torZeroMap])
  exact ShortComplex.exact_of_iso j (action_reduction_exact I M)

/-- The multiplication map with free coefficients is monic. -/
theorem free_action :
    action I (ModuleCat.of R R) =
      (λ_ (ModuleCat.of R I)).hom ≫ ModuleCat.ofHom I.subtype := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro r i
  change action I (ModuleCat.of R R) (r ⊗ₜ[R] i) =
    ((λ_ (ModuleCat.of R I)).hom ≫ ModuleCat.ofHom I.subtype) (r ⊗ₜ[R] i)
  rw [action_pure]
  change (i : R) * r = _
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  change (i : R) * r = r * i
  exact mul_comm _ _

instance free_action_mono : Mono (action I (ModuleCat.of R R)) := by
  rw [free_action]
  haveI : Mono (ModuleCat.ofHom I.subtype) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  infer_instance

include P in
theorem free_tor_zero : IsZero (torObject I (ModuleCat.of R R)) :=
  (isZero_zero _).of_iso (torAction I P _ ≪≫ kernel.ofMono (action I (ModuleCat.of R R)))

open scoped Polynomial
abbrev polynomialIdeal := Mixed.polynomialIdeal

theorem polynomial_free_nonzero :
    (1 : ℚ[X]) ⊗ₜ[ℚ[X]] (Mixed.powerElement 1 : ↥(polynomialIdeal ^ 1)) ≠ 0 := by
  intro h
  have e := congrArg (fun t => (action (polynomialIdeal ^ 1) (ModuleCat.of ℚ[X] ℚ[X])) t) h
  change action (polynomialIdeal ^ 1) (ModuleCat.of ℚ[X] ℚ[X]) (1 ⊗ₜ[ℚ[X]] Mixed.powerElement 1) =
    action (polynomialIdeal ^ 1) (ModuleCat.of ℚ[X] ℚ[X]) 0 at e
  rw [action_pure, map_zero] at e
  change (Polynomial.X : ℚ[X]) ^ 1 * 1 = 0 at e
  simp at e

theorem nonannihilated_control :
    IsZero (torObject (polynomialIdeal ^ 1) (ModuleCat.of ℚ[X] ℚ[X])) ∧
      (1 : ℚ[X]) ⊗ₜ[ℚ[X]] (Mixed.powerElement 1 : ↥(polynomialIdeal ^ 1)) ≠ 0 :=
  ⟨free_tor_zero _ (projectiveResolution _), polynomial_free_nonzero⟩

variable (J : Ideal R) (hIJ : I ≤ J)
variable (Q : ProjectiveResolution (ModuleCat.of R J))

theorem resolved_inclusion :
    inclusionTensor I M ≫ 𝟙 ((coefficientTensor M).obj (ModuleCat.of R R)) =
      (coefficientTensor M).map (Mixed.idealInclusion I J hIJ) ≫ inclusionTensor J M := by
  rw [Category.comp_id, ← Functor.map_comp, Mixed.inclusion_comp]

abbrev resolvedKernelMap : kernel (inclusionTensor I M) ⟶ kernel (inclusionTensor J M) :=
  kernel.map _ _ ((coefficientTensor M).map (Mixed.idealInclusion I J hIJ)) (𝟙 _)
    (resolved_inclusion I (M := M) J hIJ)

def resolvedMapData : ShortComplex.RightHomologyMapData (Mixed.resolvedSc I P (M := M) J hIJ Q)
    (scData I P M) (scData J Q M) where
  φQ := (coefficientTensor M).map (Mixed.idealInclusion I J hIJ)
  φH := resolvedKernelMap I (M := M) J hIJ
  commp := by
    change (coefficientTensor M).map (P.π.f 0) ≫ (coefficientTensor M).map (Mixed.idealInclusion I J hIJ) =
      (coefficientTensor M).map ((Mixed.idealLift I P J hIJ Q).f 0) ≫ (coefficientTensor M).map (Q.π.f 0)
    rw [← Functor.map_comp, ← Functor.map_comp, ProjectiveResolution.lift_commutes_zero]
  commg' := by
    rw [data_g, data_g]
    change _ = inclusionTensor I M ≫ (coefficientTensor M).map (𝟙 _)
    rw [(coefficientTensor M).map_id (ModuleCat.of R R)]
    exact (resolved_inclusion I (M := M) J hIJ).symm
  commι := by exact kernel.lift_ι _ _ _

theorem resolved_natural :
    ((Tor (ModuleCat.{u} R) 1).obj M).map (Mixed.quotientMap I J hIJ) ≫ (torKernel J Q M).hom =
      (torKernel I P M).hom ≫ resolvedKernelMap I (M := M) J hIJ := by
  simp only [torKernel, Iso.trans_hom, Category.assoc]
  have e :
      ((Tor (ModuleCat.{u} R) 1).obj M).map (Mixed.quotientMap I J hIJ) ≫
        ((quotientResolution J Q).isoLeftDerivedObj (coefficientTensor M) 1).hom =
      ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) 1).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1).map
          (Mixed.resolvedComplex I P (M := M) J hIJ Q) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality (Mixed.quotientMap I J hIJ)
      (quotientResolution I P) (quotientResolution J Q) (Mixed.spliceLift I P J hIJ Q)
      (Mixed.spliceLift_zero I P J hIJ Q) (coefficientTensor M) 1
  rw [← Category.assoc (((Tor (ModuleCat.{u} R) 1).obj M).map (Mixed.quotientMap I J hIJ)), e]
  simp only [Category.assoc]
  rw [← Category.assoc ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
    (ComplexShape.down ℕ) 1).map (Mixed.resolvedComplex I P (M := M) J hIJ Q)),
    Mixed.resolved_homology_natural I P J hIJ Q]
  simp only [Category.assoc]
  rw [(resolvedMapData I P (M := M) J hIJ Q).homologyMap_comm]
  rfl

/-- The map I/JI → R/J from the (not necessarily comparable) ideals I,J. -/
def quotientAction : (I ⧸ (J • ⊤ : Submodule R I)) →ₗ[R] (R ⧸ J) :=
  (J • ⊤ : Submodule R I).liftQ (J.mkQ.comp I.subtype) (by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ (fun _ _ => add_mem)
    intro a ha b hb
    change (J.mkQ.comp I.subtype) (a • b) = 0
    change (Submodule.Quotient.mk (a * (b : R)) : R ⧸ J) = 0
    exact (Submodule.Quotient.mk_eq_zero J).2 (Ideal.mul_mem_right _ _ ha))

theorem quotientAction_mk (x : I) :
    quotientAction I J ((J • ⊤ : Submodule R I).mkQ x) = J.mkQ (x : R) := rfl

theorem quotient_action_square :
    (Mixed.quotientTensor I J).hom ≫ ModuleCat.ofHom (quotientAction I J) =
      action I (ModuleCat.of R (R ⧸ J)) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (show R ⧸ J from a)
  change quotientAction I J (TensorProduct.quotTensorEquivQuotSMul I J
    (Ideal.Quotient.mk J r ⊗ₜ[R] b)) = action I (ModuleCat.of R (R ⧸ J)) (Ideal.Quotient.mk J r ⊗ₜ[R] b)
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, action_pure]
  change Ideal.Quotient.mk J (r * (b : R)) = (b : R) • Ideal.Quotient.mk J r
  rw [Algebra.smul_def]
  change Ideal.Quotient.mk J (r * (b : R)) = Ideal.Quotient.mk J (b : R) * Ideal.Quotient.mk J r
  rw [mul_comm r, map_mul]

def quotientTorKernel : torObject I (ModuleCat.of R (R ⧸ J)) ≅
    kernel (ModuleCat.ofHom (quotientAction I J)) :=
  torAction I P _ ≪≫ kernel.mapIso _ _ (Mixed.quotientTensor I J) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.comp_id, quotient_action_square])

/-- The intersection maps onto the actual linear kernel of I/JI → R/J. -/
def intersectionMap : (I ⊓ J : Ideal R) →ₗ[R] LinearMap.ker (quotientAction I J) :=
  ((J • ⊤ : Submodule R I).mkQ.comp (Submodule.inclusion inf_le_left)).codRestrict
    (LinearMap.ker (quotientAction I J)) (by
      intro x
      change J.mkQ (x : R) = 0
      exact (Submodule.Quotient.mk_eq_zero J).2 x.property.2)

theorem intersection_surjective : Function.Surjective (intersectionMap I J) := by
  intro z
  obtain ⟨x,hx⟩ := Submodule.mkQ_surjective (J • ⊤ : Submodule R I) z.val
  have hz := z.property
  change quotientAction I J z.val = 0 at hz
  rw [← hx, quotientAction_mk] at hz
  have hj : (x : R) ∈ J := (Submodule.Quotient.mk_eq_zero J).1 hz
  refine ⟨⟨x.val, x.property, hj⟩, Subtype.ext ?_⟩
  exact hx

theorem intersection_ker : LinearMap.ker (intersectionMap I J) =
    Submodule.comap (I ⊓ J : Ideal R).subtype (I * J : Ideal R) := by
  have e : (J • ⊤ : Submodule R I).map I.subtype = I * J := by
    rw [Submodule.map_smul'' J ⊤ I.subtype, Algebra.id.smul_eq_mul, Submodule.map_subtype_top, mul_comm]
  ext x
  change intersectionMap I J x = 0 ↔ (x : R) ∈ I * J
  rw [← e]
  constructor
  · intro hx
    have w := congrArg Subtype.val hx
    change (J • ⊤ : Submodule R I).mkQ (Submodule.inclusion inf_le_left x) = 0 at w
    exact ⟨_, (Submodule.Quotient.mk_eq_zero _).1 w, rfl⟩
  · rintro ⟨y, hy, hye⟩
    apply Subtype.ext
    change (J • ⊤ : Submodule R I).mkQ (Submodule.inclusion inf_le_left x) = 0
    apply (Submodule.Quotient.mk_eq_zero _).2
    have eq : Submodule.inclusion inf_le_left x = y := Subtype.ext hye.symm
    rwa [eq]

/-- The actual mixed quotient Tor₁ is (I∩J)/(IJ), with the ideal product pulled
back along the intersection inclusion. No containment hypothesis. -/
def intersectionTor : torObject I (ModuleCat.of R (R ⧸ J)) ≅
    ModuleCat.of R ((I ⊓ J : Ideal R) ⧸ Submodule.comap (I ⊓ J : Ideal R).subtype (I * J : Ideal R)) :=
  quotientTorKernel I P J ≪≫ ModuleCat.kernelIsoKer _ ≪≫
    ((LinearMap.quotKerEquivOfSurjective (intersectionMap I J) (intersection_surjective I J)).symm.trans
      (Submodule.quotEquivOfEq _ _ (intersection_ker I J))).toModuleIso

include P in
theorem comaximal_tor_zero (h : I ⊔ J = ⊤) :
    IsZero (torObject I (ModuleCat.of R (R ⧸ J))) := by
  have ht : Submodule.comap (I ⊓ J : Ideal R).subtype (I * J : Ideal R) = ⊤ := by
    rw [Ideal.mul_eq_inf_of_coprime h]
    ext x
    exact ⟨fun _ => trivial, fun _ => x.property⟩
  haveI : Subsingleton ((I ⊓ J : Ideal R) ⧸ Submodule.comap (I ⊓ J : Ideal R).subtype (I * J : Ideal R)) :=
    Submodule.subsingleton_quotient_iff_eq_top.2 ht
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (intersectionTor I P J)

abbrev polyFirst := polynomialIdeal ^ 1
abbrev polySecond := polynomialIdeal ^ 2

def polyIntersection : ↥(polyFirst ⊓ polySecond) :=
  ⟨Polynomial.X ^ 2, (Ideal.pow_le_pow_right (by decide : 1 ≤ 2)) (Mixed.powerElement 2).property,
    (Mixed.powerElement 2).property⟩

theorem poly_intersection_nonzero :
    (Submodule.Quotient.mk polyIntersection :
      (polyFirst ⊓ polySecond : Ideal ℚ[X]) ⧸ Submodule.comap (polyFirst ⊓ polySecond : Ideal ℚ[X]).subtype
        (polyFirst * polySecond)) ≠ 0 := by
  intro h
  have hx := (Submodule.Quotient.mk_eq_zero _).1 h
  change (Polynomial.X : ℚ[X]) ^ 2 ∈ polyFirst * polySecond at hx
  change (Polynomial.X : ℚ[X]) ^ 2 ∈ polynomialIdeal ^ 1 * polynomialIdeal ^ 2 at hx
  rw [← pow_add] at hx
  exact Mixed.power_not_mem 2 3 (by decide) hx

theorem poly_tor_nonzero : ∃ x : torObject polyFirst (ModuleCat.of ℚ[X] (ℚ[X] ⧸ polySecond)), x ≠ 0 := by
  let e := intersectionTor polyFirst (projectiveResolution _) polySecond
  refine ⟨e.inv (Submodule.Quotient.mk polyIntersection), ?_⟩
  intro h
  have w := congrArg (fun v => e.hom v) h
  change e.hom (e.inv (Submodule.Quotient.mk polyIntersection)) = _ at w
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id] at w
  exact poly_intersection_nonzero (by simpa using w)

theorem poly_action_nonzero :
    action polyFirst (ModuleCat.of ℚ[X] (ℚ[X] ⧸ polySecond)) ≠ 0 := by
  intro h
  have w := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
    ((1 : ℚ[X] ⧸ polySecond) ⊗ₜ[ℚ[X]] Mixed.powerElement 1)
  change action polyFirst (ModuleCat.of ℚ[X] (ℚ[X] ⧸ polySecond))
      ((1 : ℚ[X] ⧸ polySecond) ⊗ₜ[ℚ[X]] Mixed.powerElement 1) = 0 at w
  rw [action_pure, Algebra.smul_def, mul_one] at w
  change Ideal.Quotient.mk polySecond ((Polynomial.X : ℚ[X]) ^ 1) = 0 at w
  exact Mixed.power_not_mem 1 2 (by decide) ((Ideal.Quotient.eq_zero_iff_mem).1 w)

theorem mixed_nonannihilated_control :
    action polyFirst (ModuleCat.of ℚ[X] (ℚ[X] ⧸ polySecond)) ≠ 0 ∧
      ∃ x : torObject polyFirst (ModuleCat.of ℚ[X] (ℚ[X] ⧸ polySecond)), x ≠ 0 :=
  ⟨poly_action_nonzero, poly_tor_nonzero⟩

end
end GLCIdealResolution.Kernel
