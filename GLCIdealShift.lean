import GLCIdealKernel

/-! Dimension shift for actual Mathlib Tor via the quotient resolution splice. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ZeroObject
namespace GLCIdealResolution.Shift
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {R : Type u} [CommRing R]
variable (I : Ideal R) (P : ProjectiveResolution (ModuleCat.of R I))
variable (M : ModuleCat.{u} R)
open GLCIdealResolution.Mixed (coefficientTensor)

abbrev idealTensorComplex := ((coefficientTensor M).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

theorem tensor_succ_succ (i j : ℕ) :
    (Mixed.tensorResolution I P M).d (i+1) (j+1) = (idealTensorComplex I P M).d i j := by
  change (coefficientTensor M).map ((quotientResolution I P).complex.d (i+1) (j+1)) = _
  rw [show (quotientResolution I P).complex.d (i+1) (j+1) = P.complex.d i j from
    ChainComplex.augment_d_succ_succ _ _ (by simp) i j]
  rfl

/-- The three-term homology windows strictly agree after shifting positive degrees. -/
def window (n : ℕ) : (Mixed.tensorResolution I P M).sc' (n+3) (n+2) (n+1) ≅
    (idealTensorComplex I P M).sc' (n+2) (n+1) n :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact tensor_succ_succ I P M (n+2) (n+1)) (by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact tensor_succ_succ I P M (n+1) n)

/-- Dimension shifting in the resolved slot for every ideal, every coefficient and every n ≥ 0. -/
def dimensionShift (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n+2)).obj M).obj (ModuleCat.of R (R ⧸ I)) ≅
      ((Tor (ModuleCat.{u} R) (n+1)).obj M).obj (ModuleCat.of R I) :=
  (quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) (n+2) ≪≫
    (Mixed.tensorResolution I P M).homologyIsoSc' (n+3) (n+2) (n+1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (window I P M n) ≪≫
    ((idealTensorComplex I P M).homologyIsoSc' (n+2) (n+1) n (by simp) (by simp)).symm ≪≫
    (P.isoLeftDerivedObj (coefficientTensor M) (n+1)).symm

def shiftChosen (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n+2)).obj M).obj (ModuleCat.of R (R ⧸ I)) ≅
      ((Tor (ModuleCat.{u} R) (n+1)).obj M).obj (ModuleCat.of R I) :=
  dimensionShift I (projectiveResolution _) M n

abbrev homologyShift (n : ℕ) : (Mixed.tensorResolution I P M).homology (n+2) ≅
    (idealTensorComplex I P M).homology (n+1) :=
  (Mixed.tensorResolution I P M).homologyIsoSc' (n+3) (n+2) (n+1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (window I P M n) ≪≫
    ((idealTensorComplex I P M).homologyIsoSc' (n+2) (n+1) n (by simp) (by simp)).symm

variable {M} {N : ModuleCat.{u} R} (f : M ⟶ N)

abbrev idealMap : idealTensorComplex I P M ⟶ idealTensorComplex I P N :=
  (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} R)).map f) (ComplexShape.down ℕ)).app P.complex

theorem window_naturality (n : ℕ) :
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
      (n+3) (n+2) (n+1)).map (Mixed.mapComplex I P f) ≫ (window I P N n).hom =
    (window I P M n).hom ≫
      (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
        (n+2) (n+1) n).map (idealMap I P f) := by
  ext <;> simp [window] <;> rfl

theorem homologyShift_natural (n : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+2)).map
      (Mixed.mapComplex I P f) ≫ (homologyShift I P N n).hom =
    (homologyShift I P M n).hom ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+1)).map
        (idealMap I P f) := by
  let sh := ComplexShape.down ℕ
  let A := HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) sh (n+3) (n+2) (n+1)
    (by simp [sh]) (by simp [sh])
  let B := HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) sh (n+2) (n+1) n
    (by simp [sh]) (by simp [sh])
  have ee := A.hom.naturality (Mixed.mapComplex I P f)
  have ff := B.inv.naturality (idealMap I P f)
  change _ ≫ A.hom.app (Mixed.tensorResolution I P N) ≫
    ShortComplex.homologyMap (window I P N n).hom ≫ B.inv.app (idealTensorComplex I P N) =
    (A.hom.app (Mixed.tensorResolution I P M) ≫
      ShortComplex.homologyMap (window I P M n).hom ≫ B.inv.app (idealTensorComplex I P M)) ≫ _
  rw [← Category.assoc, ee]
  simp only [Category.assoc, Functor.comp_map]
  have w := congrArg (fun t => (ShortComplex.homologyFunctor (ModuleCat R)).map t)
    (window_naturality I P f n)
  simp only [Functor.map_comp] at w
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ =
    ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ at w
  have w' := congrArg (fun t => A.hom.app (Mixed.tensorResolution I P M) ≫ t ≫
    B.inv.app (idealTensorComplex I P N)) w
  have ff' := congrArg (fun t => A.hom.app (Mixed.tensorResolution I P M) ≫
    ShortComplex.homologyMap (window I P M n).hom ≫ t) ff
  exact (by simpa only [Category.assoc, Functor.comp_map] using w'.trans ff')

theorem dimensionShift_natural (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n+2)).map f).app (ModuleCat.of R (R ⧸ I)) ≫ (dimensionShift I P N n).hom =
      (dimensionShift I P M n).hom ≫ ((Tor (ModuleCat.{u} R) (n+1)).map f).app (ModuleCat.of R I) := by
  have e :
      ((Tor (ModuleCat.{u} R) (n+2)).map f).app (ModuleCat.of R (R ⧸ I)) =
      ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) (n+2)).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+2)).map
          (Mixed.mapComplex I P f) ≫
        ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor N) (n+2)).inv :=
    (quotientResolution I P).leftDerived_app_eq ((tensoringLeft (ModuleCat.{u} R)).map f) (n+2)
  have e' :
      ((Tor (ModuleCat.{u} R) (n+1)).map f).app (ModuleCat.of R I) =
      (P.isoLeftDerivedObj (coefficientTensor M) (n+1)).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+1)).map
          (idealMap I P f) ≫
        (P.isoLeftDerivedObj (coefficientTensor N) (n+1)).inv :=
    P.leftDerived_app_eq ((tensoringLeft (ModuleCat.{u} R)).map f) (n+1)
  rw [e, e']
  have ds (X : ModuleCat.{u} R) : (dimensionShift I P X n).hom =
    ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor X) (n+2)).hom ≫
      (homologyShift I P X n).hom ≫ (P.isoLeftDerivedObj (coefficientTensor X) (n+1)).inv := by
    simp only [dimensionShift, homologyShift, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [ds M, ds N]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+2)).map
    (Mixed.mapComplex I P f)), homologyShift_natural]
  simp only [Category.assoc]

variable (J : Ideal R) (hIJ : I ≤ J) (Q : ProjectiveResolution (ModuleCat.of R J))

abbrev idealResolvedMap :
    idealTensorComplex I P M ⟶ idealTensorComplex J Q M :=
  ((coefficientTensor M).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (Mixed.idealLift I P J hIJ Q)

theorem resolved_window_naturality (n : ℕ) :
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
      (n+3) (n+2) (n+1)).map (Mixed.resolvedComplex I P (M := M) J hIJ Q) ≫
      (window J Q M n).hom =
    (window I P M n).hom ≫
      (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
        (n+2) (n+1) n).map (idealResolvedMap I P (M := M) J hIJ Q) := by
  ext <;> simp [window] <;> rfl

theorem resolved_homologyShift (n : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+2)).map
      (Mixed.resolvedComplex I P (M := M) J hIJ Q) ≫ (homologyShift J Q M n).hom =
    (homologyShift I P M n).hom ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+1)).map
        (idealResolvedMap I P (M := M) J hIJ Q) := by
  let sh := ComplexShape.down ℕ
  let A := HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) sh (n+3) (n+2) (n+1)
    (by simp [sh]) (by simp [sh])
  let B := HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} R) sh (n+2) (n+1) n
    (by simp [sh]) (by simp [sh])
  have ee := A.hom.naturality (Mixed.resolvedComplex I P (M := M) J hIJ Q)
  have ff := B.inv.naturality (idealResolvedMap I P (M := M) J hIJ Q)
  change _ ≫ A.hom.app (Mixed.tensorResolution J Q M) ≫
    ShortComplex.homologyMap (window J Q M n).hom ≫ B.inv.app (idealTensorComplex J Q M) =
    (A.hom.app (Mixed.tensorResolution I P M) ≫
      ShortComplex.homologyMap (window I P M n).hom ≫ B.inv.app (idealTensorComplex I P M)) ≫ _
  rw [← Category.assoc, ee]
  simp only [Category.assoc, Functor.comp_map]
  have w := congrArg (fun t => (ShortComplex.homologyFunctor (ModuleCat R)).map t)
    (resolved_window_naturality I P (M := M) J hIJ Q n)
  simp only [Functor.map_comp] at w
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ =
    ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ at w
  have w' := congrArg (fun t => A.hom.app (Mixed.tensorResolution I P M) ≫ t ≫
    B.inv.app (idealTensorComplex J Q M)) w
  have ff' := congrArg (fun t => A.hom.app (Mixed.tensorResolution I P M) ≫
    ShortComplex.homologyMap (window I P M n).hom ≫ t) ff
  exact (by simpa only [Category.assoc, Functor.comp_map] using w'.trans ff')

theorem resolved_dimensionShift (n : ℕ) :
    ((Tor (ModuleCat.{u} R) (n+2)).obj M).map (Mixed.quotientMap I J hIJ) ≫
      (dimensionShift J Q M n).hom =
    (dimensionShift I P M n).hom ≫
      ((Tor (ModuleCat.{u} R) (n+1)).obj M).map (Mixed.idealInclusion I J hIJ) := by
  have e :
    ((Tor (ModuleCat.{u} R) (n+2)).obj M).map (Mixed.quotientMap I J hIJ) ≫
      ((quotientResolution J Q).isoLeftDerivedObj (coefficientTensor M) (n+2)).hom =
    ((quotientResolution I P).isoLeftDerivedObj (coefficientTensor M) (n+2)).hom ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+2)).map
        (Mixed.resolvedComplex I P (M := M) J hIJ Q) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality (Mixed.quotientMap I J hIJ)
      (quotientResolution I P) (quotientResolution J Q) (Mixed.spliceLift I P J hIJ Q)
      (Mixed.spliceLift_zero I P J hIJ Q) (coefficientTensor M) (n+2)
  have e' :
    (P.isoLeftDerivedObj (coefficientTensor M) (n+1)).inv ≫
      ((Tor (ModuleCat.{u} R) (n+1)).obj M).map (Mixed.idealInclusion I J hIJ) =
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+1)).map
      (idealResolvedMap I P (M := M) J hIJ Q) ≫
      (Q.isoLeftDerivedObj (coefficientTensor M) (n+1)).inv :=
    ProjectiveResolution.isoLeftDerivedObj_inv_naturality (Mixed.idealInclusion I J hIJ)
      P Q (Mixed.idealLift I P J hIJ Q) (ProjectiveResolution.lift_commutes_zero _ _ _)
        (coefficientTensor M) (n+1)
  have ds (I' : Ideal R) (P' : ProjectiveResolution (ModuleCat.of R I')) :
      (dimensionShift I' P' M n).hom =
      ((quotientResolution I' P').isoLeftDerivedObj (coefficientTensor M) (n+2)).hom ≫
        (homologyShift I' P' M n).hom ≫ (P'.isoLeftDerivedObj (coefficientTensor M) (n+1)).inv := by
    simp only [dimensionShift, homologyShift, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [ds I P, ds J Q]
  rw [← Category.assoc (((Tor (ModuleCat.{u} R) (n+2)).obj M).map (Mixed.quotientMap I J hIJ)), e]
  simp only [Category.assoc, e']
  rw [← Category.assoc ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) (n+2)).map
    (Mixed.resolvedComplex I P (M := M) J hIJ Q)), resolved_homologyShift]
  simp only [Category.assoc]

open DualNumber TrivSqZeroExt
local notation "D" => DualNumber ℚ
local notation "E" => GLCIdealResolution.epsilonIdeal
local notation "B" => ModuleCat.of D (D ⧸ E)

/-- Multiplication by the nilpotent generator maps onto its own ideal. -/
def epsMul : D →ₗ[D] E :=
  (LinearMap.mulLeft D ε).codRestrict E (fun _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

theorem epsMul_surjective : Function.Surjective epsMul := by
  intro y
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 y.property
  refine ⟨a, Subtype.ext ?_⟩
  change (ε : D) * a = y
  rw [mul_comm]
  exact ha

theorem epsMul_kernel : LinearMap.ker epsMul = E := by
  ext x
  change epsMul x = 0 ↔ x ∈ E
  constructor
  · intro h
    have e := congrArg Subtype.val h
    change (ε : D) * x = 0 at e
    have w := congrArg (fun t : D => t.snd) e
    have hfst : x.fst = 0 := by simpa [DualNumber.snd_mul] using w
    apply Ideal.mem_span_singleton'.2
    refine ⟨inl x.snd, ?_⟩
    apply TrivSqZeroExt.ext
    · simp [hfst]
    · simp [DualNumber.snd_mul]
  · intro h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.1 h
    apply Subtype.ext
    change (ε : D) * (a * ε) = 0
    rw [mul_left_comm, eps_mul_eps, mul_zero]

/-- The ideal (ε) is isomorphic to its residue quotient as a D-module. -/
def epsPeriodicIso : B ≅ ModuleCat.of D E :=
  ((Submodule.quotEquivOfEq _ _ epsMul_kernel.symm).trans
    (LinearMap.quotKerEquivOfSurjective epsMul epsMul_surjective)).toModuleIso

def period (n : ℕ) : ((Tor (ModuleCat.{0} D) (n+2)).obj B).obj B ≅
    ((Tor (ModuleCat.{0} D) (n+1)).obj B).obj B :=
  shiftChosen E B n ≪≫ ((Tor (ModuleCat.{0} D) (n+1)).obj B).mapIso epsPeriodicIso.symm

/-- All positive Tor groups in this nonregular example are isomorphic to Tor₁. -/
def periodicPositive (n : ℕ) : ((Tor (ModuleCat.{0} D) (n+1)).obj B).obj B ≅
    ((Tor (ModuleCat.{0} D) 1).obj B).obj B :=
  match n with
  | 0 => Iso.refl _
  | n+1 => period n ≪≫ periodicPositive n

theorem positive_nonzero (n : ℕ) :
    ∃ x : ((Tor (ModuleCat.{0} D) (n+1)).obj B).obj B, x ≠ 0 := by
  obtain ⟨x, hx⟩ := GLCIdealResolution.epsilon_tor_nonzero
  let e := periodicPositive n
  refine ⟨e.inv x, ?_⟩
  intro h
  apply hx
  have w := congrArg (fun y => e.hom y) h
  change e.hom (e.inv x) = _ at w
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id] at w
  simpa using w

theorem higher_control :
    (∃ x : ((Tor (ModuleCat.{0} D) 2).obj B).obj B, x ≠ 0) ∧
    (∃ x : ((Tor (ModuleCat.{0} D) 5).obj B).obj B, x ≠ 0) :=
  ⟨positive_nonzero 1, positive_nonzero 4⟩

theorem quotientMap_self (I : Ideal R) : Mixed.quotientMap I I le_rfl = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (show R ⧸ I from x)
  rfl

theorem idealInclusion_self (I : Ideal R) : Mixed.idealInclusion I I le_rfl = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

variable (M) in
theorem shift_independent (Q' : ProjectiveResolution (ModuleCat.of R I)) (n : ℕ) :
    dimensionShift I P M n = dimensionShift I Q' M n := by
  have e := resolved_dimensionShift I P (M := M) I le_rfl Q' n
  rw [quotientMap_self, idealInclusion_self,
    ((Tor (ModuleCat.{u} R) (n+2)).obj M).map_id,
    ((Tor (ModuleCat.{u} R) (n+1)).obj M).map_id, Category.id_comp, Category.comp_id] at e
  exact Iso.ext e.symm

variable (M) in
theorem higher_zero_of_projective [Projective (ModuleCat.of R I)] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n+2)).obj M).obj (ModuleCat.of R (R ⧸ I))) :=
  (isZero_Tor_succ_of_projective (ModuleCat.{u} R) M (ModuleCat.of R I) n).of_iso
    (shiftChosen I M n)

/-- A principal ideal generated by a non-zero-divisor is a free module of rank one. -/
def principalIso (r : R) (h : Function.Injective (fun x : R => r * x)) :
    ModuleCat.of R R ≅ ModuleCat.of R (Ideal.span {r} : Ideal R) := by
  let f : R →ₗ[R] (Ideal.span {r} : Ideal R) :=
    (LinearMap.mulLeft R r).codRestrict _ (fun _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  exact (LinearEquiv.ofBijective f ⟨fun x y e => h (congrArg Subtype.val e), by
    intro x
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.1 x.property
    exact ⟨a,Subtype.ext (by change r * a = x; rw [mul_comm,ha])⟩⟩).toModuleIso

variable (M) in
theorem higher_zero_of_regular (r : R) (h : Function.Injective (fun x : R => r*x)) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n+2)).obj M).obj (ModuleCat.of R (R ⧸ (Ideal.span {r} : Ideal R)))) := by
  letI : Projective (ModuleCat.of R R) := IsProjective.iff_projective.mp inferInstance
  letI : Projective (ModuleCat.of R (Ideal.span {r} : Ideal R)) :=
    Projective.of_iso (principalIso r h) inferInstance
  exact higher_zero_of_projective _ M n

open scoped Polynomial
theorem polynomial_higher_zero (n : ℕ) :
    IsZero (((Tor (ModuleCat.{0} ℚ[X]) (n+2)).obj
      (ModuleCat.of ℚ[X] (ℚ[X] ⧸ (Ideal.span {Polynomial.X} : Ideal ℚ[X])))).obj
      (ModuleCat.of ℚ[X] (ℚ[X] ⧸ (Ideal.span {Polynomial.X} : Ideal ℚ[X])))) :=
  higher_zero_of_regular _ Polynomial.X (mul_right_injective₀ Polynomial.X_ne_zero) n

end
end GLCIdealResolution.Shift
