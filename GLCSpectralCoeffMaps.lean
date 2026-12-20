import GLCSpectralLaurentCoeff

/-! Naturality of the Laurent augmentation Tor comparison in the coefficient
module, with a nontrivial Jordan inclusion and quotient regression. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LaurentPolynomial
open scoped ZeroObject TensorProduct
namespace GLCSpectral.LaurentUnit.Derived.Coeff.Maps
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable (k : Type u) [Field k]
local notation "A" => LaurentPolynomial k
attribute [local instance 5] residue
attribute [local instance high] Semiring.toModule
variable {M N : ModuleCat.{u} (LaurentPolynomial k)} (f : M ⟶ N)

theorem difference_natural : difference k M ≫ f = f ≫ difference k N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change f ((T 1 - 1 : A) • m) = (T 1 - 1 : A) • f m
  exact map_smul f.hom _ _

abbrev mapComplex : coeffComplex k M ⟶ coeffComplex k N :=
  (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} A)).map f) (ComplexShape.down ℕ)).app (atUnit k).complex

abbrev mapSc (i j l : ℕ) :
    (coeffComplex k M).sc' i j l ⟶ (coeffComplex k N).sc' i j l :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} A) (ComplexShape.down ℕ) i j l).map (mapComplex k f)

theorem map_middle :
    (mapComplex k f).f 1 ≫ (ρ_ N).hom = (ρ_ M).hom ≫ f := by
  change f ▷ (𝟙_ (ModuleCat.{u} A)) ≫ (ρ_ N).hom = _
  exact rightUnitor_naturality f

theorem tor_map (n : ℕ) : ((Tor (ModuleCat.{u} A) n).map f).app (ModuleCat.of A k) =
    ((atUnit k).isoLeftDerivedObj (coeffTensor k M) n).hom ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) n).map
        (mapComplex k f) ≫
      ((atUnit k).isoLeftDerivedObj (coeffTensor k N) n).inv := by
  exact (atUnit k).leftDerived_app_eq ((tensoringLeft (ModuleCat.{u} A)).map f) n

variable (M) in
abbrev scOne := (coeffComplex k M).sc' 2 1 0

variable (M) in
theorem scOne_zero : (scOne k M).f = 0 := by
  change (coeffComplex k M).d 2 1 = 0
  rw [show (coeffComplex k M).d 2 1 = (coeffTensor k M).map ((two (boundary k)).d 2 1) from rfl,
    higher (boundary k) 0, Functor.map_zero]

variable (M) in
theorem scOne_boundary : (scOne k M).g = (coeffTensor k M).map (ModuleCat.ofHom (boundary k)) := by
  change (coeffTensor k M).map ((two (boundary k)).d 1 0) = _
  rw [first]

variable (M) in
abbrev dataOne := ShortComplex.LeftHomologyData.ofHasKernel (scOne k M) (scOne_zero k M)

abbrev localKernelMap : kernel (scOne k M).g ⟶ kernel (scOne k N).g :=
  kernel.map _ _ (mapSc k f 2 1 0).τ₂ (mapSc k f 2 1 0).τ₃
    (mapSc k f 2 1 0).comm₂₃.symm

theorem local_homology_map :
    ShortComplex.homologyMap (mapSc k f 2 1 0) ≫ (dataOne k N).homologyIso.hom =
      (dataOne k M).homologyIso.hom ≫ localKernelMap k f := by
  let d := ShortComplex.LeftHomologyMapData.ofIsLimitKernelFork (mapSc k f 2 1 0)
    (scOne_zero k M) _ (kernelIsKernel (scOne k M).g)
    (scOne_zero k N) _ (kernelIsKernel (scOne k N).g)
    (localKernelMap k f) (by
      change kernel.ι (scOne k M).g ≫ (mapSc k f 2 1 0).τ₂ = localKernelMap k f ≫ kernel.ι (scOne k N).g
      exact (kernel.lift_ι _ _ _).symm)
  exact d.homologyMap_comm

theorem homology_sc_natural :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) 1).map (mapComplex k f) ≫
      ((coeffComplex k N).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom =
    ((coeffComplex k M).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
      ShortComplex.homologyMap (mapSc k f 2 1 0) := by
  exact (HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} A) (ComplexShape.down ℕ) 2 1 0
    (by simp) (by simp)).hom.naturality (mapComplex k f)

variable (M) in
abbrev kernelCompare : kernel (scOne k M).g ≅ kernel (difference k M) :=
  kernelIsoOfEq (scOne_boundary k M) ≪≫
    kernel.mapIso _ _ (ρ_ M) (ρ_ M) (boundary_square k M)

theorem kernelCompare_read :
    (kernelCompare k M).hom ≫ kernel.ι (difference k M) =
      kernel.ι (scOne k M).g ≫ (ρ_ M).hom := by
  simp only [kernelCompare, Iso.trans_hom, Category.assoc, kernel.mapIso_hom, kernel.lift_ι, kernelIsoOfEq_hom_comp_ι_assoc]

theorem kernel_compare_natural :
    localKernelMap k f ≫ (kernelCompare k N).hom =
      (kernelCompare k M).hom ≫ kernel.map _ _ f f (difference_natural k f) := by
  apply (cancel_mono (kernel.ι (difference k N))).1
  simp only [Category.assoc, kernel.lift_ι]
  rw [kernelCompare_read, ← Category.assoc (localKernelMap k f)]
  rw [kernel.lift_ι]
  rw [Category.assoc, show (mapSc k f 2 1 0).τ₂ ≫ (ρ_ N).hom = (ρ_ M).hom ≫ f from map_middle k f]
  simpa only [Category.assoc] using congrArg (fun t => t ≫ f) (kernelCompare_read (M := M) k).symm

variable (M) in
theorem tor_one_read : (torOne k M).hom =
    ((atUnit k).isoLeftDerivedObj (coeffTensor k M) 1).hom ≫
      ((coeffComplex k M).homologyIsoSc' 2 1 0 (by simp) (by simp)).hom ≫
      (dataOne k M).homologyIso.hom ≫ (kernelCompare k M).hom := by
  rfl

theorem tor_one_natural :
    ((Tor (ModuleCat.{u} A) 1).map f).app (ModuleCat.of A k) ≫ (torOne k N).hom =
      (torOne k M).hom ≫ kernel.map _ _ f f (difference_natural k f) := by
  rw [tor_map, tor_one_read, tor_one_read]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((HomologicalComplex.homologyFunctor (ModuleCat.{u} A)
    (ComplexShape.down ℕ) 1).map (mapComplex k f)), homology_sc_natural]
  simp only [Category.assoc]
  rw [← Category.assoc (ShortComplex.homologyMap (mapSc k f 2 1 0)), local_homology_map]
  simp only [Category.assoc]
  rw [kernel_compare_natural]

theorem map_zero :
    (mapComplex k f).f 0 ≫ (ρ_ N).hom = (ρ_ M).hom ≫ f := by
  change f ▷ (𝟙_ (ModuleCat.{u} A)) ≫ (ρ_ N).hom = _
  exact rightUnitor_naturality f

variable (M) in
abbrev scZero := (coeffComplex k M).sc' 1 0 0

variable (M) in
theorem scZero_zero : (scZero k M).g = 0 := by
  change (coeffComplex k M).d 0 0 = 0
  exact (coeffComplex k M).shape 0 0 (by simp)

variable (M) in
theorem scZero_boundary : (scZero k M).f = (coeffTensor k M).map (ModuleCat.ofHom (boundary k)) := by
  change (coeffTensor k M).map ((two (boundary k)).d 1 0) = _
  rw [first]

variable (M) in
abbrev dataZero := ShortComplex.LeftHomologyData.ofHasCokernel (scZero k M) (scZero_zero k M)

abbrev localCokernelMap : cokernel (scZero k M).f ⟶ cokernel (scZero k N).f :=
  cokernel.map _ _ (mapSc k f 1 0 0).τ₁ (mapSc k f 1 0 0).τ₂
    (mapSc k f 1 0 0).comm₁₂.symm

theorem local_homology_map_zero :
    ShortComplex.homologyMap (mapSc k f 1 0 0) ≫ (dataZero k N).homologyIso.hom =
      (dataZero k M).homologyIso.hom ≫ localCokernelMap k f := by
  let d := ShortComplex.LeftHomologyMapData.ofIsColimitCokernelCofork (mapSc k f 1 0 0)
    (scZero_zero k M) _ (cokernelIsCokernel (scZero k M).f)
    (scZero_zero k N) _ (cokernelIsCokernel (scZero k N).f)
    (localCokernelMap k f) (by
      change (mapSc k f 1 0 0).τ₂ ≫ cokernel.π (scZero k N).f =
        cokernel.π (scZero k M).f ≫ localCokernelMap k f
      exact (cokernel.π_desc _ _ _).symm)
  exact d.homologyMap_comm

theorem homology_sc_zero_natural :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.down ℕ) 0).map (mapComplex k f) ≫
      ((coeffComplex k N).homologyIsoSc' 1 0 0 (by simp) (by simp)).hom =
    ((coeffComplex k M).homologyIsoSc' 1 0 0 (by simp) (by simp)).hom ≫
      ShortComplex.homologyMap (mapSc k f 1 0 0) := by
  exact (HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} A) (ComplexShape.down ℕ) 1 0 0
    (by simp) (by simp)).hom.naturality (mapComplex k f)

variable (M) in
abbrev cokernelCompare : cokernel (scZero k M).f ≅ cokernel (difference k M) :=
  cokernelIsoOfEq (scZero_boundary k M) ≪≫
    cokernel.mapIso _ _ (ρ_ M) (ρ_ M) (boundary_square k M)

theorem cokernelCompare_read :
    cokernel.π (scZero k M).f ≫ (cokernelCompare k M).hom =
      (ρ_ M).hom ≫ cokernel.π (difference k M) := by
  simp only [cokernelCompare, Iso.trans_hom, ← Category.assoc, π_comp_cokernelIsoOfEq_hom,
    cokernel.mapIso_hom, cokernel.π_desc]

theorem cokernel_compare_natural :
    localCokernelMap k f ≫ (cokernelCompare k N).hom =
      (cokernelCompare k M).hom ≫ cokernel.map _ _ f f (difference_natural k f) := by
  apply (cancel_epi (cokernel.π (scZero k M).f)).1
  rw [← Category.assoc, ← Category.assoc, cokernel.π_desc, Category.assoc, cokernelCompare_read,
    ← Category.assoc, show (mapSc k f 1 0 0).τ₂ ≫ (ρ_ N).hom = (ρ_ M).hom ≫ f from map_zero k f]
  rw [cokernelCompare_read, Category.assoc, Category.assoc, cokernel.π_desc]

variable (M) in
theorem tor_zero_read : (torZero k M).hom =
    ((atUnit k).isoLeftDerivedObj (coeffTensor k M) 0).hom ≫
      ((coeffComplex k M).homologyIsoSc' 1 0 0 (by simp) (by simp)).hom ≫
      (dataZero k M).homologyIso.hom ≫ (cokernelCompare k M).hom := by
  rfl

theorem tor_zero_natural :
    ((Tor (ModuleCat.{u} A) 0).map f).app (ModuleCat.of A k) ≫ (torZero k N).hom =
      (torZero k M).hom ≫ cokernel.map _ _ f f (difference_natural k f) := by
  rw [tor_map, tor_zero_read, tor_zero_read]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((HomologicalComplex.homologyFunctor (ModuleCat.{u} A)
    (ComplexShape.down ℕ) 0).map (mapComplex k f)), homology_sc_zero_natural]
  simp only [Category.assoc]
  rw [← Category.assoc (ShortComplex.homologyMap (mapSc k f 1 0 0)), local_homology_map_zero]
  simp only [Category.assoc]
  rw [cokernel_compare_natural]

open DualNumber TrivSqZeroExt

theorem jordan_fst_T (n : ℤ) : (jordanEval k (T n)).fst = 1 := by
  have h : Units.map (fstHom k k k).toRingHom.toMonoidHom (jordanUnit k) = 1 := by
    apply Units.ext
    simp [jordanUnit]
  rw [jordanEval, eval₂_T]
  have h' := congrArg Units.val (map_zpow (Units.map (fstHom k k k).toRingHom.toMonoidHom) (jordanUnit k) n)
  rw [h, one_zpow] at h'
  exact h'

theorem jordan_fst (a : A) : (jordanEval k a).fst = atOne k a := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, fst_add, hp, hq, map_add]
  | C_mul_T n a =>
    rw [map_mul, fst_mul, jordan_fst_T, mul_one, jordanEval, eval₂_C, map_mul, atOne_C, atOne_T, mul_one]
    rfl

def jordanIn : ModuleCat.of A k ⟶ jordan k :=
  ConcreteCategory.ofHom (C := ModuleCat.{u} A) (X := ModuleCat.of A k) (Y := jordan k)
    { toFun := fun a => inr a
      map_add' := fun x y => by exact inr_add k x y
      map_smul' := fun r a => by
        change inr (atOne k r * a) = (jordanEval k r) * inr a
        apply TrivSqZeroExt.ext
        · simp
        · simp only [snd_inr, DualNumber.snd_mul, fst_inr, mul_zero, add_zero, jordan_fst] }

def jordanOut : jordan k ⟶ ModuleCat.of A k :=
  ConcreteCategory.ofHom (C := ModuleCat.{u} A) (X := jordan k) (Y := ModuleCat.of A k)
    { toFun := fun x => x.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change (jordanEval k r * (show DualNumber k from x)).fst = atOne k r * (show DualNumber k from x).fst
        rw [fst_mul, jordan_fst] }

theorem trivial_delta : difference k (ModuleCat.of A k) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change atOne k (T 1 - 1) * a = 0
  simp

theorem jordanOut_in : jordanIn k ≫ jordanOut k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (inr (R := k) a).fst = 0
  rfl

theorem jordanIn_difference : jordanIn k ≫ difference k (jordan k) = 0 :=
  by rw [← difference_natural, trivial_delta, zero_comp]

theorem difference_jordanOut : difference k (jordan k) ≫ jordanOut k = 0 :=
  by rw [difference_natural, trivial_delta, comp_zero]

/-- These four tests distinguish the invariant and coinvariant functor maps. -/
theorem kernel_jordanIn_ne_zero :
    kernel.map _ _ (jordanIn ℚ) (jordanIn ℚ) (difference_natural ℚ (jordanIn ℚ)) ≠ 0 := by
  intro h
  have e : kernel.ι (difference ℚ (ModuleCat.of (LaurentPolynomial ℚ) ℚ)) ≫ jordanIn ℚ = 0 := by
    rw [← kernel.lift_ι (difference ℚ (jordan ℚ))
      (kernel.ι (difference ℚ (ModuleCat.of (LaurentPolynomial ℚ) ℚ)) ≫ jordanIn ℚ)
      (by simp [← difference_natural]), show kernel.lift _ _ _ =
      kernel.map _ _ (jordanIn ℚ) (jordanIn ℚ) (difference_natural ℚ (jordanIn ℚ)) from rfl, h, zero_comp]
  have hi : IsIso (kernel.ι (difference ℚ (ModuleCat.of (LaurentPolynomial ℚ) ℚ))) := by
    rw [trivial_delta]
    infer_instance
  have z : jordanIn ℚ = 0 := (cancel_epi (kernel.ι _)).1 (by rw [e, comp_zero])
  have w := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom z) (1 : ℚ)
  have w' := congrArg (fun v : jordan ℚ => (show DualNumber ℚ from v).snd) w
  change (1 : ℚ) = 0 at w'
  norm_num at w'

theorem kernel_jordanOut_zero :
    kernel.map _ _ (jordanOut ℚ) (jordanOut ℚ) (difference_natural ℚ (jordanOut ℚ)) = 0 := by
  apply (cancel_mono (kernel.ι _)).1
  rw [kernel.lift_ι, zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := (kernel.ι (difference ℚ (jordan ℚ))) x
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (kernel.condition (difference ℚ (jordan ℚ)))) x
  change (difference ℚ (jordan ℚ)) y = 0 at h
  rw [jordan_apply] at h
  have h' := congrArg (fun v : DualNumber ℚ => v.snd) h
  change (show DualNumber ℚ from y).fst = 0
  simpa [DualNumber.snd_mul] using h'

theorem cokernel_jordanIn_zero :
    cokernel.map _ _ (jordanIn ℚ) (jordanIn ℚ) (difference_natural ℚ (jordanIn ℚ)) = 0 := by
  apply (cancel_epi (cokernel.π _)).1
  rw [cokernel.π_desc, comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cokernel.condition (difference ℚ (jordan ℚ))))
    (inl a : DualNumber ℚ)
  change (cokernel.π (difference ℚ (jordan ℚ))) ((difference ℚ (jordan ℚ)) (inl a)) = 0 at h
  rw [jordan_apply] at h
  change (cokernel.π (difference ℚ (jordan ℚ))) (inr a) = 0
  have e : (ε : DualNumber ℚ) * inl a = inr a := by
    apply TrivSqZeroExt.ext
    · simp
    · simp only [DualNumber.snd_mul, fst_inl, snd_inl, fst_inr, snd_inr, mul_zero, zero_add, one_mul]
      change (1 : ℚ) * a = a
      exact one_mul a
  rwa [e] at h

theorem cokernel_jordanOut_ne_zero :
    cokernel.map _ _ (jordanOut ℚ) (jordanOut ℚ) (difference_natural ℚ (jordanOut ℚ)) ≠ 0 := by
  intro h
  have e : jordanOut ℚ ≫ cokernel.π (difference ℚ (ModuleCat.of (LaurentPolynomial ℚ) ℚ)) = 0 := by
    have h' := congrArg (fun t => cokernel.π (difference ℚ (jordan ℚ)) ≫ t) h
    simpa only [cokernel.π_desc, comp_zero] using h'
  have hi : IsIso (cokernel.π (difference ℚ (ModuleCat.of (LaurentPolynomial ℚ) ℚ))) := by
    rw [trivial_delta]
    infer_instance
  have z : jordanOut ℚ = 0 := (cancel_mono (cokernel.π _)).1 (by rw [e, zero_comp])
  have w := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom z) (1 : DualNumber ℚ)
  change (1 : ℚ) = 0 at w
  norm_num at w

/-- Actual Tor maps distinguish the two directions in a nontrivial extension. -/
theorem jordan_tor_control :
    ((Tor (ModuleCat.{0} (LaurentPolynomial ℚ)) 1).map (jordanIn ℚ)).app
      (ModuleCat.of (LaurentPolynomial ℚ) ℚ) ≠ 0 ∧
    ((Tor (ModuleCat.{0} (LaurentPolynomial ℚ)) 1).map (jordanOut ℚ)).app
      (ModuleCat.of (LaurentPolynomial ℚ) ℚ) = 0 ∧
    ((Tor (ModuleCat.{0} (LaurentPolynomial ℚ)) 0).map (jordanIn ℚ)).app
      (ModuleCat.of (LaurentPolynomial ℚ) ℚ) = 0 ∧
    ((Tor (ModuleCat.{0} (LaurentPolynomial ℚ)) 0).map (jordanOut ℚ)).app
      (ModuleCat.of (LaurentPolynomial ℚ) ℚ) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have e := tor_one_natural ℚ (jordanIn ℚ)
    rw [h, zero_comp] at e
    exact kernel_jordanIn_ne_zero ((cancel_epi (torOne ℚ _).hom).1 (by rw [← e, comp_zero]))
  · apply (cancel_mono (torOne ℚ _).hom).1
    rw [tor_one_natural, kernel_jordanOut_zero, comp_zero, zero_comp]
  · apply (cancel_mono (torZero ℚ _).hom).1
    rw [tor_zero_natural, cokernel_jordanIn_zero, comp_zero, zero_comp]
  · intro h
    have e := tor_zero_natural ℚ (jordanOut ℚ)
    rw [h, zero_comp] at e
    exact cokernel_jordanOut_ne_zero ((cancel_epi (torZero ℚ _).hom).1 (by rw [← e, comp_zero]))

end
end GLCSpectral.LaurentUnit.Derived.Coeff.Maps
