import GLCSpectralLaurentTor
import Mathlib.Algebra.Homology.Augment
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
open CategoryTheory.MonoidalCategory
open scoped TensorProduct ZeroObject

/-! Splice a projective resolution onto a short exact module sequence with projective middle. -/
open CategoryTheory CategoryTheory.Limits
namespace GLCIdealResolution
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
variable {R : Type u} [CommRing R]
variable (S : ShortComplex (ModuleCat.{u} R)) (P : ProjectiveResolution S.X₁)

abbrev spliceComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  P.complex.augment (P.π.f 0 ≫ S.f) (by simp)

def spliceMap : spliceComplex S P ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj S.X₃ :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨S.g, by simp [S.zero]⟩

theorem splice_map_zero : (spliceMap S P).f 0 = S.g :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem splice_zero_exact (hS : S.ShortExact) :
    Function.Exact ((spliceComplex S P).d 1 0) (S.g) := by
  have hp : Function.Surjective (P.π.f 0) := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hs := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
  intro x
  change S.g x = 0 ↔ x ∈ Set.range (fun y => S.f (P.π.f 0 y))
  rw [hs x]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hp y
    exact ⟨z, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨P.π.f 0 y, rfl⟩

theorem splice_one_exact (hS : S.ShortExact) :
    (spliceComplex S P).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  have hP := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (ShortComplex.mk (P.complex.d 1 0) (P.π.f 0) P.complex_d_comp_π_f_zero)).1
      (ShortComplex.exact_of_g_is_cokernel _ P.isColimitCokernelCofork)
  have hi := hS.moduleCat_injective_f
  intro x
  change S.f (P.π.f 0 x) = 0 ↔ x ∈ Set.range (P.complex.d 1 0)
  rw [← hP x]
  constructor
  · intro hx
    apply hi
    simpa only [map_zero] using hx
  · intro hx
    rw [hx, map_zero]

theorem splice_higher_exact (n : ℕ) :
    (spliceComplex S P).ExactAt (n+2) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+3) (n+2) (n+1) (by simp) (by simp)]
  exact P.exact_succ n

def splice (hS : S.ShortExact) [Projective S.X₂] :
    ProjectiveResolution S.X₃ where
  complex := spliceComplex S P
  projective := by
    rintro (_|n)
    · exact inferInstanceAs (Projective S.X₂)
    · exact P.projective n
  π := spliceMap S P
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      refine ⟨?_, ?_⟩
      · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        change Function.Exact ((spliceComplex S P).d 1 0) ((spliceMap S P).f 0)
        rw [splice_map_zero]
        exact splice_zero_exact S P hS
      · change Epi ((spliceMap S P).f 0)
        rw [splice_map_zero]
        exact (ModuleCat.epi_iff_surjective _).2 hS.moduleCat_surjective_g
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · cases n with
        | zero => exact splice_one_exact S P hS
        | succ n => exact splice_higher_exact S P n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

variable (I : Ideal R)

def idealSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom I.subtype)
    (ModuleCat.ofHom I.mkQ) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero I).mpr x.property)

theorem ideal_shortExact : (idealSequence I).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    intro x
    change (Submodule.Quotient.mk x : R ⧸ I) = 0 ↔ x ∈ Set.range I.subtype
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, fun ⟨y,hy⟩ => hy ▸ y.property⟩
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective I)

def quotientResolution (P : ProjectiveResolution (ModuleCat.of R I)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ I)) := by
  letI : Projective (idealSequence I).X₂ := by
    change Projective (ModuleCat.of R R)
    exact IsProjective.iff_projective.mp inferInstance
  exact splice (idealSequence I) P (ideal_shortExact I)

abbrev residueTensor : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸ I))

theorem tensor_subtype_zero : (residueTensor I).map (ModuleCat.ofHom I.subtype) = 0 := by
  apply (cancel_mono (ρ_ (ModuleCat.of R (R ⧸ I))).hom).1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change ((ρ_ (ModuleCat.of R (R ⧸ I))).hom)
    (((ModuleCat.of R (R ⧸ I)) ◁ ModuleCat.ofHom I.subtype) (a ⊗ₜ[R] x)) = 0
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  change (x : R) • a = 0
  rw [Algebra.smul_def]
  have e : Ideal.Quotient.mk I (x : R) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 x.property
  change Ideal.Quotient.mk I (x : R) * a = 0
  rw [e, zero_mul]

variable (P' : ProjectiveResolution (ModuleCat.of R I))

abbrev tensorResolution := ((residueTensor I).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (quotientResolution I P').complex

theorem tensor_out_zero : (tensorResolution I P').d 1 0 = 0 := by
  change (residueTensor I).map (P'.π.f 0 ≫ ModuleCat.ofHom I.subtype) = 0
  rw [Functor.map_comp, tensor_subtype_zero, comp_zero]

theorem tensor_in : (tensorResolution I P').d 2 1 = (residueTensor I).map (P'.complex.d 1 0) := rfl

def tensorCotangent : (residueTensor I).obj (ModuleCat.of R I) ≅ ModuleCat.of R I.Cotangent :=
  (TensorProduct.quotTensorEquivQuotSMul I I).toModuleIso

theorem tensorCotangent_one (x : I) :
    (tensorCotangent I).hom ((1 : R ⧸ I) ⊗ₜ[R] x) = I.toCotangent x := by
  change TensorProduct.quotTensorEquivQuotSMul I I (Ideal.Quotient.mk I 1 ⊗ₜ[R] x) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  rfl

def quotientTensorCokernel : IsColimit (CokernelCofork.ofπ
    ((residueTensor I).map (P'.π.f 0))
    (by simp only [← Functor.map_comp, P'.complex_d_comp_π_f_zero, Functor.map_zero] :
      (residueTensor I).map (P'.complex.d 1 0) ≫ (residueTensor I).map (P'.π.f 0) = 0)) :=
  by
    letI : PreservesColimit (parallelPair (P'.complex.d 1 0) 0) (residueTensor I) :=
      inferInstanceAs (PreservesColimit _ (tensorLeft (ModuleCat.of R (R ⧸ I))))
    exact isColimitCoforkMapOfIsColimit' (residueTensor I) P'.complex_d_comp_π_f_zero P'.isColimitCokernelCofork

def tensorCokernelIso : cokernel ((residueTensor I).map (P'.complex.d 1 0)) ≅
    (residueTensor I).obj (ModuleCat.of R I) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (quotientTensorCokernel I P')

@[reassoc] theorem tensorCokernelIso_read :
    cokernel.π ((residueTensor I).map (P'.complex.d 1 0)) ≫ (tensorCokernelIso I P').hom =
      (residueTensor I).map (P'.π.f 0) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) (quotientTensorCokernel I P') WalkingParallelPair.one

def torOneCotangentWith : ((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ I))).obj
    (ModuleCat.of R (R ⧸ I)) ≅ ModuleCat.of R I.Cotangent :=
  let Q := tensorResolution I P'
  (quotientResolution I P').isoLeftDerivedObj (residueTensor I) 1 ≪≫
    Q.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofHasCokernel (Q.sc' 2 1 0) (tensor_out_zero I P')).homologyIso ≪≫
    cokernelIsoOfEq (tensor_in I P') ≪≫ tensorCokernelIso I P' ≪≫ tensorCotangent I

def torOneCotangent : ((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ I))).obj
    (ModuleCat.of R (R ⧸ I)) ≅ ModuleCat.of R I.Cotangent :=
  torOneCotangentWith I (projectiveResolution (ModuleCat.of R I))

/-- The degree-one quotient of the tensored splice maps to actual bundled Tor₁. -/
def classMap : (tensorResolution I P').X 1 ⟶
    ((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ I))).obj (ModuleCat.of R (R ⧸ I)) :=
  let Q := tensorResolution I P'
  cokernel.π (Q.sc' 2 1 0).f ≫
    (ShortComplex.LeftHomologyData.ofHasCokernel (Q.sc' 2 1 0) (tensor_out_zero I P')).homologyIso.inv ≫
    (Q.homologyIsoSc' 2 1 0 (by simp) (by simp)).inv ≫
    ((quotientResolution I P').isoLeftDerivedObj (residueTensor I) 1).inv

theorem classMap_read : classMap I P' ≫ (torOneCotangentWith I P').hom =
    (residueTensor I).map (P'.π.f 0) ≫ (tensorCotangent I).hom := by
  dsimp only [classMap, torOneCotangentWith, Iso.trans_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, π_comp_cokernelIsoOfEq_hom_assoc,
    tensorCokernelIso_read_assoc]

theorem classMap_one (x : P'.complex.X 0) :
    (torOneCotangentWith I P').hom (classMap I P' ((1 : R ⧸ I) ⊗ₜ[R] x)) =
      I.toCotangent (P'.π.f 0 x) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (classMap_read I P'))
    ((1 : R ⧸ I) ⊗ₜ[R] x)
  change (torOneCotangentWith I P').hom (classMap I P' ((1 : R ⧸ I) ⊗ₜ[R] x)) =
    (tensorCotangent I).hom (((ModuleCat.of R (R ⧸ I)) ◁ P'.π.f 0) ((1 : R ⧸ I) ⊗ₜ[R] x)) at h
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, tensorCotangent_one] at h
  exact h

/-- A contractible resolution of the zero ideal forces a nonzero incoming differential
after tensoring; the outgoing map is still zero. -/
def bottomResolution : ProjectiveResolution (ModuleCat.of ℚ (⊥ : Ideal ℚ)) :=
  GLCSpectral.LaurentUnit.Derived.free (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
    (0 : ℚ →ₗ[ℚ] (⊥ : Ideal ℚ)) (fun _ _ h => h) (by
      intro x
      constructor
      · intro _
        exact ⟨x, rfl⟩
      · intro _
        rfl) (by
      intro x
      refine ⟨0, ?_⟩
      apply Subtype.ext
      exact (show (x : ℚ) = 0 from x.property).symm)

theorem incoming_nonzero : (tensorResolution (⊥ : Ideal ℚ) bottomResolution).d 2 1 ≠ 0 := by
  rw [tensor_in]
  change (residueTensor (⊥ : Ideal ℚ)).map
    ((GLCSpectral.LaurentUnit.Derived.two (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).d 1 0) ≠ 0
  rw [GLCSpectral.LaurentUnit.Derived.first]
  change (residueTensor (⊥ : Ideal ℚ)).map (𝟙 (ModuleCat.of ℚ ℚ)) ≠ 0
  rw [(residueTensor (⊥ : Ideal ℚ)).map_id (ModuleCat.of ℚ ℚ)]
  intro h
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
    ((1 : ℚ ⧸ (⊥ : Ideal ℚ)) ⊗ₜ[ℚ] (1 : ℚ))
  have e' := congrArg (fun x => (ρ_ (ModuleCat.of ℚ (ℚ ⧸ (⊥ : Ideal ℚ)))).hom x) e
  change ((ρ_ (ModuleCat.of ℚ (ℚ ⧸ (⊥ : Ideal ℚ)))).hom)
    ((1 : ℚ ⧸ (⊥ : Ideal ℚ)) ⊗ₜ[ℚ] (1 : ℚ)) = _ at e'
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at e'
  change (1 : ℚ ⧸ (⊥ : Ideal ℚ)) = (ρ_ (ModuleCat.of ℚ (ℚ ⧸ (⊥ : Ideal ℚ)))).hom 0 at e'
  rw [map_zero] at e'
  exact one_ne_zero e'

theorem incoming_control :
    (tensorResolution (⊥ : Ideal ℚ) bottomResolution).d 1 0 = 0 ∧
    (tensorResolution (⊥ : Ideal ℚ) bottomResolution).d 2 1 ≠ 0 :=
  ⟨tensor_out_zero _ _, incoming_nonzero⟩

open DualNumber
def epsilonIdeal : Ideal (DualNumber ℚ) := Ideal.span {ε}
def epsilonElement : epsilonIdeal := ⟨ε, Ideal.subset_span (by simp)⟩

theorem epsilon_nonzero : epsilonIdeal.toCotangent epsilonElement ≠ 0 := by
  intro h
  have hx := (Ideal.toCotangent_eq_zero epsilonIdeal epsilonElement).1 h
  have hsq : epsilonIdeal ^ 2 = ⊥ := by
    rw [epsilonIdeal, Ideal.span_singleton_pow, pow_two, eps_mul_eps]
    simp
  rw [hsq, Ideal.mem_bot] at hx
  have w := congrArg (fun x : DualNumber ℚ => x.snd) hx
  change (1 : ℚ) = 0 at w
  norm_num at w

theorem epsilon_tor_nonzero : ∃ x : (((Tor (ModuleCat.{0} (DualNumber ℚ)) 1).obj
    (ModuleCat.of (DualNumber ℚ) ((DualNumber ℚ) ⧸ epsilonIdeal))).obj
    (ModuleCat.of (DualNumber ℚ) ((DualNumber ℚ) ⧸ epsilonIdeal))), x ≠ 0 := by
  refine ⟨(torOneCotangent epsilonIdeal).inv (epsilonIdeal.toCotangent epsilonElement), ?_⟩
  intro h
  have e := congrArg (fun x => (torOneCotangent epsilonIdeal).hom x) h
  change (torOneCotangent epsilonIdeal).hom ((torOneCotangent epsilonIdeal).inv (epsilonIdeal.toCotangent epsilonElement)) = _ at e
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id] at e
  exact epsilon_nonzero (by simpa using e)

theorem bottom_tor_zero : IsZero (((Tor (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ (ℚ ⧸ (⊥ : Ideal ℚ)))).obj (ModuleCat.of ℚ (ℚ ⧸ (⊥ : Ideal ℚ)))) := by
  haveI : Subsingleton (⊥ : Ideal ℚ) := by
    constructor
    intro x y
    apply Subtype.ext
    exact (show (x : ℚ) = 0 from x.property).trans (show (y : ℚ) = 0 from y.property).symm
  haveI : Subsingleton (⊥ : Ideal ℚ).Cotangent := by
    exact Function.Surjective.subsingleton (Ideal.toCotangent_surjective (⊥ : Ideal ℚ))
  exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (⊥ : Ideal ℚ).Cotangent)).of_iso
    (torOneCotangentWith (⊥ : Ideal ℚ) bottomResolution)

theorem epsilon_normalized (P'' : ProjectiveResolution (ModuleCat.of (DualNumber ℚ) epsilonIdeal)) :
    ∃ x : P''.complex.X 0, P''.π.f 0 x = epsilonElement ∧
      classMap epsilonIdeal P'' ((1 : (DualNumber ℚ) ⧸ epsilonIdeal) ⊗ₜ[DualNumber ℚ] x) ≠ 0 := by
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (P''.π.f 0)).1 inferInstance epsilonElement
  refine ⟨x, hx, ?_⟩
  intro h
  have e := classMap_one epsilonIdeal P'' x
  rw [h, map_zero, hx] at e
  exact epsilon_nonzero e.symm

end
end GLCIdealResolution
