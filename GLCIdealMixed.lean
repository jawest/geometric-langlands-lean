import GLCIdealResolution
import Mathlib.Algebra.Polynomial.Div

/-! Tor in degree one with coefficients annihilated by an arbitrary ideal. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ZeroObject Polynomial
namespace GLCIdealResolution.Mixed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {R : Type u} [CommRing R]
variable (I : Ideal R) (P : ProjectiveResolution (ModuleCat.of R I))
variable (M : ModuleCat.{u} R)

/-- The ideal acts trivially on the coefficient module. -/
def Killed : Prop := ∀ (i : I) (m : M), (i : R) • m = 0

abbrev coefficientTensor : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  (tensoringLeft (ModuleCat.{u} R)).obj M

theorem tensor_subtype_zero (h : Killed I M) :
    (coefficientTensor M).map (ModuleCat.ofHom I.subtype) = 0 := by
  apply (cancel_mono (ρ_ M).hom).1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change ((ρ_ M).hom) ((M ◁ ModuleCat.ofHom I.subtype) (a ⊗ₜ[R] x)) = 0
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  exact h x a

abbrev tensorResolution := ((coefficientTensor M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (quotientResolution I P).complex

theorem tensor_out_zero (h : Killed I M) : (tensorResolution I P M).d 1 0 = 0 := by
  change (coefficientTensor M).map (P.π.f 0 ≫ ModuleCat.ofHom I.subtype) = 0
  rw [Functor.map_comp, tensor_subtype_zero I M h, comp_zero]

theorem tensor_in : (tensorResolution I P M).d 2 1 = (coefficientTensor M).map (P.complex.d 1 0) := rfl

def tensorCokernel : IsColimit (CokernelCofork.ofπ
    ((coefficientTensor M).map (P.π.f 0))
    (by simp only [← Functor.map_comp, P.complex_d_comp_π_f_zero, Functor.map_zero] :
      (coefficientTensor M).map (P.complex.d 1 0) ≫ (coefficientTensor M).map (P.π.f 0) = 0)) := by
  letI : PreservesColimit (parallelPair (P.complex.d 1 0) 0) (coefficientTensor M) :=
    inferInstanceAs (PreservesColimit _ (tensorLeft M))
  exact isColimitCoforkMapOfIsColimit' (coefficientTensor M) P.complex_d_comp_π_f_zero P.isColimitCokernelCofork

def tensorCokernelIso : cokernel ((coefficientTensor M).map (P.complex.d 1 0)) ≅
    (coefficientTensor M).obj (ModuleCat.of R I) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (tensorCokernel I P M)

@[reassoc] theorem tensorCokernelIso_read :
    cokernel.π ((coefficientTensor M).map (P.complex.d 1 0)) ≫ (tensorCokernelIso I P M).hom =
      (coefficientTensor M).map (P.π.f 0) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) (tensorCokernel I P M) WalkingParallelPair.one

abbrev torObject := ((Tor (ModuleCat.{u} R) 1).obj M).obj (ModuleCat.of R (R ⧸ I))

def torTensor (h : Killed I M) : torObject I M ≅ (coefficientTensor M).obj (ModuleCat.of R I) :=
  let Q := tensorResolution I P M
  (quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) 1 ≪≫
    Q.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofHasCokernel (Q.sc' 2 1 0) (tensor_out_zero I P M h)).homologyIso ≪≫
    cokernelIsoOfEq (tensor_in I P M) ≪≫ tensorCokernelIso I P M

def classMap (h : Killed I M) : (tensorResolution I P M).X 1 ⟶ torObject I M :=
  let Q := tensorResolution I P M
  cokernel.π (Q.sc' 2 1 0).f ≫
    (ShortComplex.LeftHomologyData.ofHasCokernel (Q.sc' 2 1 0) (tensor_out_zero I P M h)).homologyIso.inv ≫
    (Q.homologyIsoSc' 2 1 0 (by simp) (by simp)).inv ≫
    ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) 1).inv

theorem classMap_read (h : Killed I M) :
    classMap I P M h ≫ (torTensor I P M h).hom =
      (coefficientTensor M).map (P.π.f 0) := by
  dsimp only [classMap, torTensor, Iso.trans_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, π_comp_cokernelIsoOfEq_hom_assoc,
    tensorCokernelIso_read_assoc, tensorCokernelIso_read]

theorem classMap_pure (h : Killed I M) (m : M) (x : P.complex.X 0) :
    (torTensor I P M h).hom (classMap I P M h (m ⊗ₜ[R] x)) = m ⊗ₜ[R] (P.π.f 0 x) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (classMap_read I P M h)) (m ⊗ₜ[R] x)
  exact e

instance classMap_epi (h : Killed I M) : Epi (classMap I P M h) := by
  dsimp only [classMap]
  infer_instance

variable {M} {N : ModuleCat.{u} R} (f : M ⟶ N)
variable (hM : Killed I M) (hN : Killed I N)

abbrev mapComplex : tensorResolution I P M ⟶ tensorResolution I P N :=
  (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} R)).map f) (ComplexShape.down ℕ)).app
    (quotientResolution I P).complex

abbrev mapSc : (tensorResolution I P M).sc' 2 1 0 ⟶ (tensorResolution I P N).sc' 2 1 0 :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ) 2 1 0).map
    (mapComplex I P f)

abbrev scData (M : ModuleCat.{u} R) (h : Killed I M) :=
  ShortComplex.LeftHomologyData.ofHasCokernel ((tensorResolution I P M).sc' 2 1 0)
    (tensor_out_zero I P M h)

abbrev cokernelMap :
    cokernel ((tensorResolution I P M).sc' 2 1 0).f ⟶
      cokernel ((tensorResolution I P N).sc' 2 1 0).f :=
  cokernel.map _ _ (mapSc I P f).τ₁ (mapSc I P f).τ₂ (mapSc I P f).comm₁₂.symm

theorem sc_homology_natural :
    ShortComplex.homologyMap (mapSc I P f) ≫ (scData I P N hN).homologyIso.hom =
      (scData I P M hM).homologyIso.hom ≫ cokernelMap I P f := by
  let d := ShortComplex.LeftHomologyMapData.ofIsColimitCokernelCofork (mapSc I P f)
    (tensor_out_zero I P M hM) _ (cokernelIsCokernel ((tensorResolution I P M).sc' 2 1 0).f)
    (tensor_out_zero I P N hN) _ (cokernelIsCokernel ((tensorResolution I P N).sc' 2 1 0).f)
    (cokernelMap I P f) (by exact (cokernel.π_desc _ _ _).symm)
  exact d.homologyMap_comm

theorem sc_homology_inv_natural :
    (scData I P M hM).homologyIso.inv ≫ ShortComplex.homologyMap (mapSc I P f) =
      cokernelMap I P f ≫ (scData I P N hN).homologyIso.inv := by
  apply (cancel_mono (scData I P N hN).homologyIso.hom).1
  simp only [Category.assoc, sc_homology_natural I P f hM hN, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem homology_sc_natural :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1).map (mapComplex I P f) ≫
      ((tensorResolution I P N).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom =
    ((tensorResolution I P M).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
      ShortComplex.homologyMap (mapSc I P f) := by
  exact (HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) (ComplexShape.down ℕ) 2 1 0
    (by simp) (by simp)).hom.naturality (mapComplex I P f)

theorem homology_sc_inv_natural :
    ((tensorResolution I P M).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1).map (mapComplex I P f) =
    ShortComplex.homologyMap (mapSc I P f) ≫
      ((tensorResolution I P N).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv := by
  apply (cancel_mono ((tensorResolution I P N).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom).1
  simp only [Category.assoc, homology_sc_natural I P f, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem tor_map :
    ((Tor (ModuleCat.{u} R) 1).map f).app (ModuleCat.of R (R ⧸ I)) =
      ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) 1).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1).map (mapComplex I P f) ≫
        ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor N) 1).inv :=
  (quotientResolution I P).leftDerived_app_eq ((tensoringLeft (ModuleCat.{u} R)).map f) 1

theorem classMap_natural :
    (mapComplex I P f).f 1 ≫ classMap I P N hN =
      classMap I P M hM ≫ ((Tor (ModuleCat.{u} R) 1).map f).app (ModuleCat.of R (R ⧸ I)) := by
  rw [tor_map I P f]
  dsimp only [classMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((tensorResolution I P M).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv,
    homology_sc_inv_natural I P f]
  simp only [Category.assoc]
  rw [← Category.assoc (scData I P M hM).homologyIso.inv,
    sc_homology_inv_natural I P f hM hN]
  simp only [Category.assoc]
  rw [← Category.assoc (cokernel.π ((tensorResolution I P M).sc' 2 1 0).f),
    cokernel.π_desc]
  simp only [Category.assoc]
  rfl

theorem natural :
    ((Tor (ModuleCat.{u} R) 1).map f).app (ModuleCat.of R (R ⧸ I)) ≫ (torTensor I P N hN).hom =
      (torTensor I P M hM).hom ≫ f ▷ ModuleCat.of R I := by
  apply (cancel_epi (classMap I P M hM)).1
  rw [← Category.assoc, ← classMap_natural I P f hM hN, Category.assoc,
    classMap_read]
  rw [← Category.assoc, classMap_read]
  exact ((tensoringLeft (ModuleCat.{u} R)).map f).naturality (P.π.f 0) |>.symm

variable (J : Ideal R) (hIJ : I ≤ J)

include hIJ in
theorem killedQuotient : Killed I (ModuleCat.of R (R ⧸ J)) := by
  intro i m
  change (i : R) • (show R ⧸ J from m) = 0
  rw [Algebra.smul_def]
  change Ideal.Quotient.mk J (i : R) * m = 0
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 (hIJ i.property), zero_mul]

def quotientTensor : (coefficientTensor (ModuleCat.of R (R ⧸ J))).obj (ModuleCat.of R I) ≅
    ModuleCat.of R (I ⧸ (J • ⊤ : Submodule R I)) :=
  (TensorProduct.quotTensorEquivQuotSMul I J).toModuleIso

def mixedQuotient : torObject I (ModuleCat.of R (R ⧸ J)) ≅
    ModuleCat.of R (I ⧸ (J • ⊤ : Submodule R I)) :=
  torTensor I P _ (killedQuotient I J hIJ) ≪≫ quotientTensor I J

theorem mixedQuotient_class_one (x : P.complex.X 0) :
    (mixedQuotient I P J hIJ).hom
      (classMap I P (ModuleCat.of R (R ⧸ J)) (killedQuotient I J hIJ)
        ((1 : R ⧸ J) ⊗ₜ[R] x)) =
    (J • ⊤ : Submodule R I).mkQ (P.π.f 0 x) := by
  change (quotientTensor I J).hom ((torTensor I P _ (killedQuotient I J hIJ)).hom
    (classMap I P _ (killedQuotient I J hIJ) ((1 : R ⧸ J) ⊗ₜ[R] x))) = _
  rw [classMap_pure, show (1 : R ⧸ J) = Ideal.Quotient.mk J 1 from rfl]
  change TensorProduct.quotTensorEquivQuotSMul I J
    (Ideal.Quotient.mk J 1 ⊗ₜ[R] (P.π.f 0 x)) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  rfl

/-- A quotient transition in the fixed ring R. -/
def quotientMap : ModuleCat.of R (R ⧸ I) ⟶ ModuleCat.of R (R ⧸ J) :=
  ModuleCat.ofHom (Submodule.mapQ I J (LinearMap.id : R →ₗ[R] R) (by exact hIJ))

def idealInclusion : ModuleCat.of R I ⟶ ModuleCat.of R J :=
  ModuleCat.ofHom (Submodule.inclusion hIJ)

theorem quotientMap_mk (r : R) : quotientMap I J hIJ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := rfl

theorem inclusion_comp : idealInclusion I J hIJ ≫ ModuleCat.ofHom J.subtype =
    ModuleCat.ofHom I.subtype := rfl

variable (Q : ProjectiveResolution (ModuleCat.of R J))

abbrev idealLift : P.complex ⟶ Q.complex :=
  ProjectiveResolution.lift (idealInclusion I J hIJ) P Q

/-- Extend a projective lift of I → J by the identity of the ambient free module. -/
def spliceLift : (quotientResolution I P).complex ⟶ (quotientResolution J Q).complex where
  f | 0 => 𝟙 _
    | n+1 => (idealLift I P J hIJ Q).f n
  comm' := by
    intro i j hrel
    rcases i with (_|i) <;> rcases j with (_|j)
    · simp
    · simp [HomologicalComplex.shape]
    · cases i with
      | zero =>
        change (idealLift I P J hIJ Q).f 0 ≫ Q.π.f 0 ≫ ModuleCat.ofHom J.subtype =
          (P.π.f 0 ≫ ModuleCat.ofHom I.subtype) ≫ 𝟙 _
        rw [ProjectiveResolution.lift_commutes_zero_assoc, inclusion_comp, Category.comp_id]
      | succ i => simp [HomologicalComplex.shape, ComplexShape.down]
    · change (idealLift I P J hIJ Q).f i ≫ (quotientResolution J Q).complex.d (i+1) (j+1) =
        (quotientResolution I P).complex.d (i+1) (j+1) ≫ (idealLift I P J hIJ Q).f j
      rw [show (quotientResolution J Q).complex.d (i+1) (j+1) = Q.complex.d i j from
        ChainComplex.augment_d_succ_succ _ _ (by simp) i j,
        show (quotientResolution I P).complex.d (i+1) (j+1) = P.complex.d i j from
        ChainComplex.augment_d_succ_succ _ _ (by simp) i j]
      exact (idealLift I P J hIJ Q).comm i j

theorem spliceLift_zero :
    (spliceLift I P J hIJ Q).f 0 ≫ (quotientResolution J Q).π.f 0 =
      (quotientResolution I P).π.f 0 ≫ quotientMap I J hIJ := by
  change 𝟙 _ ≫ (spliceMap (idealSequence J) Q).f 0 =
      (spliceMap (idealSequence I) P).f 0 ≫ quotientMap I J hIJ
  rw [Category.id_comp, splice_map_zero, splice_map_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

variable (hJ : Killed J M)

abbrev resolvedComplex : tensorResolution I P M ⟶ tensorResolution J Q M :=
  ((coefficientTensor M).mapHomologicalComplex (ComplexShape.down ℕ)).map (spliceLift I P J hIJ Q)

abbrev resolvedSc : (tensorResolution I P M).sc' 2 1 0 ⟶ (tensorResolution J Q M).sc' 2 1 0 :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ) 2 1 0).map
    (resolvedComplex I P (M := M) J hIJ Q)

abbrev resolvedCokernel :
    cokernel ((tensorResolution I P M).sc' 2 1 0).f ⟶
      cokernel ((tensorResolution J Q M).sc' 2 1 0).f :=
  cokernel.map _ _ (resolvedSc I P (M := M) J hIJ Q).τ₁
    (resolvedSc I P (M := M) J hIJ Q).τ₂ (resolvedSc I P (M := M) J hIJ Q).comm₁₂.symm

theorem resolved_sc_natural :
    ShortComplex.homologyMap (resolvedSc I P (M := M) J hIJ Q) ≫ (scData J Q M hJ).homologyIso.hom =
      (scData I P M hM).homologyIso.hom ≫ resolvedCokernel I P (M := M) J hIJ Q := by
  let d := ShortComplex.LeftHomologyMapData.ofIsColimitCokernelCofork (resolvedSc I P (M := M) J hIJ Q)
    (tensor_out_zero I P M hM) _ (cokernelIsCokernel ((tensorResolution I P M).sc' 2 1 0).f)
    (tensor_out_zero J Q M hJ) _ (cokernelIsCokernel ((tensorResolution J Q M).sc' 2 1 0).f)
    (resolvedCokernel I P (M := M) J hIJ Q) (by exact (cokernel.π_desc _ _ _).symm)
  exact d.homologyMap_comm

theorem resolved_sc_inv_natural :
    (scData I P M hM).homologyIso.inv ≫ ShortComplex.homologyMap (resolvedSc I P (M := M) J hIJ Q) =
      resolvedCokernel I P (M := M) J hIJ Q ≫ (scData J Q M hJ).homologyIso.inv := by
  apply (cancel_mono (scData J Q M hJ).homologyIso.hom).1
  simp only [Category.assoc, resolved_sc_natural I P hM J hIJ Q hJ,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem resolved_homology_natural :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1).map
      (resolvedComplex I P (M := M) J hIJ Q) ≫
      ((tensorResolution J Q M).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom =
    ((tensorResolution I P M).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
      ShortComplex.homologyMap (resolvedSc I P (M := M) J hIJ Q) := by
  exact (HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) (ComplexShape.down ℕ) 2 1 0
    (by simp) (by simp)).hom.naturality (resolvedComplex I P (M := M) J hIJ Q)

theorem resolved_homology_inv_natural :
    ((tensorResolution I P M).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1).map
        (resolvedComplex I P (M := M) J hIJ Q) =
    ShortComplex.homologyMap (resolvedSc I P (M := M) J hIJ Q) ≫
      ((tensorResolution J Q M).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv := by
  apply (cancel_mono ((tensorResolution J Q M).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom).1
  simp only [Category.assoc, resolved_homology_natural I P J hIJ Q, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem resolved_tor_map :
    ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) 1).inv ≫
      ((Tor (ModuleCat.{u} R) 1).obj M).map (quotientMap I J hIJ) =
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 1).map
      (resolvedComplex I P (M := M) J hIJ Q) ≫
      ((quotientResolution J Q).isoLeftDerivedObj (coefficientTensor M) 1).inv := by
  exact ProjectiveResolution.isoLeftDerivedObj_inv_naturality (quotientMap I J hIJ)
    (quotientResolution I P) (quotientResolution J Q) (spliceLift I P J hIJ Q)
    (spliceLift_zero I P J hIJ Q) (coefficientTensor M) 1

theorem resolved_class_natural :
    (resolvedComplex I P (M := M) J hIJ Q).f 1 ≫ classMap J Q M hJ =
      classMap I P M hM ≫ ((Tor (ModuleCat.{u} R) 1).obj M).map (quotientMap I J hIJ) := by
  dsimp only [classMap]
  simp only [Category.assoc, resolved_tor_map I P J hIJ Q]
  rw [← Category.assoc ((tensorResolution I P M).homologyIsoSc' 2 1 0 (by simp) (by simp)).inv,
    resolved_homology_inv_natural I P J hIJ Q]
  simp only [Category.assoc]
  rw [← Category.assoc (scData I P M hM).homologyIso.inv,
    resolved_sc_inv_natural I P hM J hIJ Q hJ]
  simp only [Category.assoc]
  rw [← Category.assoc (cokernel.π ((tensorResolution I P M).sc' 2 1 0).f),
    cokernel.π_desc]
  simp only [Category.assoc]
  rfl

theorem resolved_natural :
    ((Tor (ModuleCat.{u} R) 1).obj M).map (quotientMap I J hIJ) ≫ (torTensor J Q M hJ).hom =
      (torTensor I P M hM).hom ≫ (coefficientTensor M).map (idealInclusion I J hIJ) := by
  apply (cancel_epi (classMap I P M hM)).1
  rw [← Category.assoc, ← resolved_class_natural I P hM J hIJ Q hJ, Category.assoc,
    classMap_read]
  rw [← Category.assoc, classMap_read]
  change (coefficientTensor M).map ((idealLift I P J hIJ Q).f 0) ≫
    (coefficientTensor M).map (Q.π.f 0) =
    (coefficientTensor M).map (P.π.f 0) ≫ (coefficientTensor M).map (idealInclusion I J hIJ)
  rw [← Functor.map_comp, ← Functor.map_comp, ProjectiveResolution.lift_commutes_zero]

/-- The diagonal map on actual Tor groups induced by the quotient transition. -/
def diagonal : torObject I (ModuleCat.of R (R ⧸ I)) ⟶
    torObject J (ModuleCat.of R (R ⧸ J)) :=
  ((Tor (ModuleCat.{u} R) 1).map (quotientMap I J hIJ)).app (ModuleCat.of R (R ⧸ I)) ≫
    ((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ J))).map (quotientMap I J hIJ)

def cotangentMap : ModuleCat.of R I.Cotangent ⟶ ModuleCat.of R J.Cotangent :=
  ModuleCat.ofHom (Ideal.mapCotangent I J (AlgHom.id R R) (by exact hIJ))

theorem cotangentMap_class (x : I) :
    cotangentMap I J hIJ (I.toCotangent x) = J.toCotangent (idealInclusion I J hIJ x) := rfl

theorem cotangent_square :
    (quotientMap I J hIJ ▷ ModuleCat.of R I) ≫
      (coefficientTensor (ModuleCat.of R (R ⧸ J))).map (idealInclusion I J hIJ) ≫
      (tensorCotangent J).hom =
    (tensorCotangent I).hom ≫ cotangentMap I J hIJ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (show R ⧸ I from a)
  change (tensorCotangent J).hom (((ModuleCat.of R (R ⧸ J)) ◁ idealInclusion I J hIJ)
    ((quotientMap I J hIJ ▷ ModuleCat.of R I) (Ideal.Quotient.mk I r ⊗ₜ[R] b))) =
    cotangentMap I J hIJ ((tensorCotangent I).hom (Ideal.Quotient.mk I r ⊗ₜ[R] b))
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, quotientMap_mk,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  change TensorProduct.quotTensorEquivQuotSMul J J
    (Ideal.Quotient.mk J r ⊗ₜ[R] idealInclusion I J hIJ b) =
    cotangentMap I J hIJ (TensorProduct.quotTensorEquivQuotSMul I I (Ideal.Quotient.mk I r ⊗ₜ[R] b))
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
  change J.toCotangent (r • idealInclusion I J hIJ b) =
    cotangentMap I J hIJ (I.toCotangent (r • b))
  rw [cotangentMap_class, map_smul]
  change r • J.toCotangent ((idealInclusion I J hIJ).hom b) =
    J.toCotangent ((idealInclusion I J hIJ).hom (r • b))
  rw [map_smul, map_smul]

theorem cotangent_comparison (I : Ideal R) (P : ProjectiveResolution (ModuleCat.of R I)) :
    (torOneCotangentWith I P).hom =
      (torTensor I P (ModuleCat.of R (R ⧸ I)) (killedQuotient I I le_rfl)).hom ≫
        (tensorCotangent I).hom := by
  rfl

theorem diagonal_natural :
    diagonal I J hIJ ≫ (torOneCotangentWith J Q).hom =
      (torOneCotangentWith I P).hom ≫ cotangentMap I J hIJ := by
  rw [cotangent_comparison, cotangent_comparison]
  dsimp only [diagonal]
  simp only [Category.assoc]
  rw [← Category.assoc (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ J))).map (quotientMap I J hIJ)),
    resolved_natural I P (killedQuotient I J hIJ) J hIJ Q (killedQuotient J J le_rfl)]
  simp only [Category.assoc]
  rw [← Category.assoc (((Tor (ModuleCat.{u} R) 1).map (quotientMap I J hIJ)).app (ModuleCat.of R (R ⧸ I))),
    natural I P (quotientMap I J hIJ) (killedQuotient I I le_rfl) (killedQuotient I J hIJ)]
  simp only [Category.assoc]
  rw [cotangent_square I J hIJ]

theorem diagonal_natural_chosen :
    diagonal I J hIJ ≫ (torOneCotangent J).hom =
      (torOneCotangent I).hom ≫ cotangentMap I J hIJ :=
  diagonal_natural I (projectiveResolution _) J hIJ (projectiveResolution _)

/-- If the smaller ideal is contained in the square of the larger ideal, the
actual diagonal transition on Tor₁ is zero. -/
theorem diagonal_zero (h : I ≤ J ^ 2) : diagonal I J hIJ = 0 := by
  have z : cotangentMap I J hIJ = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := I.toCotangent_surjective x
    change cotangentMap I J hIJ (I.toCotangent y) = 0
    rw [cotangentMap_class, Ideal.toCotangent_eq_zero]
    exact h y.property
  apply (cancel_mono (torOneCotangent J).hom).1
  rw [diagonal_natural_chosen, z, comp_zero, zero_comp]

theorem diagonal_nonzero (x : I) (h : (x : R) ∉ J ^ 2) :
    diagonal I J hIJ ≠ 0 := by
  intro z
  have e := diagonal_natural_chosen I J hIJ
  rw [z, zero_comp] at e
  have e' : cotangentMap I J hIJ = 0 :=
    (cancel_epi (torOneCotangent I).hom).1 (by rw [comp_zero, ← e])
  have w := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e') (I.toCotangent x)
  change cotangentMap I J hIJ (I.toCotangent x) = 0 at w
  rw [cotangentMap_class, Ideal.toCotangent_eq_zero] at w
  exact h w

def polynomialIdeal : Ideal ℚ[X] := Ideal.span {Polynomial.X}

theorem power_not_mem (m n : ℕ) (h : m < n) :
    (Polynomial.X : ℚ[X]) ^ m ∉ polynomialIdeal ^ n := by
  rw [polynomialIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro e
  have v := e m h
  simp at v

def powerElement (n : ℕ) : ↥(polynomialIdeal ^ n) :=
  ⟨Polynomial.X ^ n, by
    rw [polynomialIdeal, Ideal.span_singleton_pow]
    exact Ideal.subset_span (by simp)⟩

theorem power_class_nonzero (n : ℕ) (hn : 0 < n) :
    (polynomialIdeal ^ n).toCotangent (powerElement n) ≠ 0 := by
  intro h
  have e := (Ideal.toCotangent_eq_zero _ _).1 h
  change Polynomial.X ^ n ∈ (polynomialIdeal ^ n)^2 at e
  rw [← pow_mul] at e
  exact power_not_mem n (n*2) (by omega) e

theorem square_to_first_zero :
    diagonal (polynomialIdeal ^ 2) polynomialIdeal (Ideal.pow_le_self (by decide)) = 0 :=
  diagonal_zero _ _ _ le_rfl

theorem cube_to_square_nonzero :
    diagonal (polynomialIdeal ^ 3) (polynomialIdeal ^ 2) (Ideal.pow_le_pow_right (by decide)) ≠ 0 := by
  apply diagonal_nonzero _ _ _ (powerElement 3)
  change (Polynomial.X : ℚ[X]) ^ 3 ∉ (polynomialIdeal ^ 2)^2
  rw [← pow_mul]
  exact power_not_mem 3 4 (by decide)

/-- A generator in the source conormal is carried to its literal class in J/J². -/
theorem diagonal_class (x : I) :
    (torOneCotangent J).hom (diagonal I J hIJ ((torOneCotangent I).inv (I.toCotangent x))) =
      J.toCotangent (idealInclusion I J hIJ x) := by
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (diagonal_natural_chosen I J hIJ))
    ((torOneCotangent I).inv (I.toCotangent x))
  change (torOneCotangent J).hom (diagonal I J hIJ ((torOneCotangent I).inv (I.toCotangent x))) =
      cotangentMap I J hIJ ((torOneCotangent I).hom ((torOneCotangent I).inv (I.toCotangent x))) at e
  have e0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Iso.inv_hom_id (torOneCotangent I)))
    (I.toCotangent x)
  change (torOneCotangent I).hom ((torOneCotangent I).inv (I.toCotangent x)) = I.toCotangent x at e0
  rw [e0, cotangentMap_class] at e
  exact e

/-- The nonzero class of X² is killed by the first thickening transition, but
the nonzero class of X³ survives the second. These are actual bundled Tor maps. -/
theorem polynomial_controls :
    ((polynomialIdeal ^ 2).toCotangent (powerElement 2) ≠ 0) ∧
    diagonal (polynomialIdeal ^ 2) polynomialIdeal (Ideal.pow_le_self (by decide)) = 0 ∧
    (torOneCotangent (polynomialIdeal ^ 2)).hom
      (diagonal (polynomialIdeal ^ 3) (polynomialIdeal ^ 2) (Ideal.pow_le_pow_right (by decide))
        ((torOneCotangent (polynomialIdeal ^ 3)).inv ((polynomialIdeal ^ 3).toCotangent (powerElement 3)))) ≠ 0 := by
  refine ⟨power_class_nonzero 2 (by decide), square_to_first_zero, ?_⟩
  rw [diagonal_class, Ne, Ideal.toCotangent_eq_zero]
  change (Polynomial.X : ℚ[X]) ^ 3 ∉ (polynomialIdeal ^ 2)^2
  rw [← pow_mul]
  exact power_not_mem 3 4 (by decide)

end
end GLCIdealResolution.Mixed
