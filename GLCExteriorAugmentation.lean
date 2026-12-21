import GLCExteriorBaseChange

/-! Canonical algebra augmentation of the actual exterior Koszul complex.
The degree-zero exactness is proved without the regularity hypothesis;
regularity is used only in positive degrees. -/
open CategoryTheory CategoryTheory.Limits ExteriorAlgebra
open GLCExteriorComplex GLCExteriorSplit GLCKoszulExterior GLCExteriorBaseChange
open RingTheory.Sequence
open scoped Pointwise TensorProduct

namespace GLCExteriorAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R : Type u} [CommRing R]

section General

variable {V : Type u} [AddCommGroup V] [Module R V] (I : Ideal R)

def augmentation : E R V →ₐ[R] R ⧸ I :=
  (Ideal.Quotient.mkₐ R I).comp ExteriorAlgebra.algebraMapInv

theorem augmentation_scalar (r : R) :
    augmentation (V:=V) I (algebraMap R (E R V) r) = Ideal.Quotient.mk I r := by
  rw [AlgHom.commutes]; rfl

theorem augmentation_generator (v : V) : augmentation I (ι R v) = 0 := by
  change Ideal.Quotient.mk I (ExteriorAlgebra.algebraMapInv (ι R v)) = 0
  unfold ExteriorAlgebra.algebraMapInv
  rw [ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply,map_zero]

theorem augmentation_positive {i : ℕ} {x : E R V} (hx : x ∈ ⋀[R]^i V) :
    0 < i → augmentation I x = 0 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => omega
  | add x y p hx hy ix iy =>
    intro hp
    rw [map_add,ix hp,iy hp,add_zero]
  | mem_mul m hm p x hx ih =>
    intro hp
    obtain ⟨v,rfl⟩ := hm
    rw [map_mul,augmentation_generator,zero_mul]

/-- The actual augmentation commutes with contraction into the zero
differential quotient, provided every vector evaluates into the ideal. -/
theorem augmentation_D (l : Module.Dual R V) (hl : ∀ v, l v ∈ I) (x : E R V) :
    augmentation I (D l x) = 0 := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [D_scalar,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | ι_mul x v hx =>
    rw [D_insert,map_sub,map_smul,map_mul,augmentation_generator,zero_mul,sub_zero]
    change Ideal.Quotient.mk I (l v) * augmentation I x = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (hl v), zero_mul]

def degreeZeroAug : grade R V 0 →ₗ[R] R ⧸ I :=
  (augmentation (V:=V) I).toLinearMap.comp (Submodule.subtype _)

theorem degreeZeroAug_scalar (r : R) :
    degreeZeroAug I (scalarGradeMap (V:=V) r) = Ideal.Quotient.mk I r :=
  augmentation_scalar I r

theorem degreeZeroAug_read (x : grade R V 0) :
    degreeZeroAug I x = Ideal.Quotient.mk I (scalarRead x) := rfl

theorem degreeZeroAug_surj : Function.Surjective (degreeZeroAug (V:=V) I) := by
  intro b
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨scalarGradeMap r, degreeZeroAug_scalar I r⟩

theorem aug_diff_zero (l : Module.Dual R V) (hl : ∀ v, l v ∈ I) :
    (complex l).d 1 0 ≫ ModuleCat.ofHom (degreeZeroAug I) = 0 := by
  rw [differential]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact augmentation_D I l hl (show grade R V 1 from x).val

def chainAug (l : Module.Dual R V) (hl : ∀ v, l v ∈ I) :
    complex l ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸ I)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (degreeZeroAug I),aug_diff_zero I l hl⟩

theorem chainAug_zero (l : Module.Dual R V) (hl : ∀ v, l v ∈ I) :
    (chainAug I l hl).f 0 = ModuleCat.ofHom (degreeZeroAug I) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem scalarRead_diff_ι (l : Module.Dual R V) (v : V) :
    scalarRead (diff l 0 (degreeOne R V v)) = l v := by
  change ExteriorAlgebra.algebraMapInv (D l (ι R v)) = l v
  rw [show D l (ι R v) = algebraMap R (E R V) (l v) from CliffordAlgebra.contractLeft_ι _ _ _,
    ExteriorAlgebra.algebraMap_leftInverse]

theorem diff_ι (l : Module.Dual R V) (v : V) :
    diff l 0 (degreeOne R V v) = scalarGradeMap (V:=V) (l v) := by
  apply scalarEquiv.injective
  change scalarRead (diff l 0 (degreeOne R V v)) = scalarRead (scalarGradeMap (V:=V) (l v))
  rw [scalarRead_diff_ι,scalarRead_write]

/-- Every homogeneous degree-one element comes from the actual linear
exterior generator map. -/
theorem degreeOne_surj : Function.Surjective (degreeOne R V) := by
  intro x
  have hx := x.property
  change (x:E R V) ∈ (LinearMap.range (ι R : V →ₗ[R] E R V)) ^ (1:ℕ) at hx
  rw [pow_one] at hx
  obtain ⟨v,hv⟩ := hx
  exact ⟨v,Subtype.ext hv⟩

/-- Exactness at degree zero holds whenever the ideal is the image of the
functional. No regularity is needed for this first window. -/
theorem exact_degreeZero (l : Module.Dual R V)
    (hi : (I : Submodule R R) = LinearMap.range l) :
    Function.Exact (diff l 0) (degreeZeroAug I) := by
  intro x
  constructor
  · intro hx
    rw [degreeZeroAug_read,Ideal.Quotient.eq_zero_iff_mem] at hx
    change scalarRead x ∈ (I : Submodule R R) at hx
    rw [hi] at hx
    obtain ⟨v,hv⟩ := hx
    refine ⟨degreeOne R V v, ?_⟩
    rw [diff_ι,hv,scalarWrite_read]
  · rintro ⟨y,rfl⟩
    obtain ⟨v,rfl⟩ := degreeOne_surj y
    rw [diff_ι,degreeZeroAug_scalar,Ideal.Quotient.eq_zero_iff_mem]
    change l v ∈ (I : Submodule R R)
    rw [hi]
    exact LinearMap.mem_range_self l v

end General

section Coordinates

variable {n : ℕ} (l : Module.Dual R (Fin n → R))

abbrev coordIdeal := Ideal.ofList (values l)

theorem coordinate_expansion (x : Fin n → R) :
    x = ∑ j : Fin n, x j • (Pi.single j (1:R) : Fin n → R) := by
  classical
  funext i
  simp [Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq',eq_comm]

theorem value_mem (j : Fin n) : l (Pi.single j 1) ∈ coordIdeal l :=
  Ideal.subset_span (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

theorem coordIdeal_range : (coordIdeal l : Submodule R R) = LinearMap.range l := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact LinearMap.mem_range_self l _
  · rintro _ ⟨v,rfl⟩
    rw [coordinate_expansion v, map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    exact Submodule.smul_mem _ _ (value_mem l j)

theorem coord_mem (v : Fin n → R) : l v ∈ coordIdeal l := by
  rw [coordIdeal_range]
  exact LinearMap.mem_range_self l v

theorem coord_aug_exact : Function.Exact (diff l 0) (degreeZeroAug (coordIdeal l)) :=
  exact_degreeZero (coordIdeal l) l (coordIdeal_range l)

theorem mem_of_range (I : Ideal R) (hi : (I : Submodule R R) = LinearMap.range l)
    (v : Fin n → R) : l v ∈ I := by
  rw [hi]
  exact LinearMap.mem_range_self l v

/-- The explicit algebra augmentation is the augmentation of a genuine
projective resolution for every weakly regular coordinate sequence. -/
def canonicalResolutionOfIdeal (I : Ideal R) (hi : (I : Submodule R R) = LinearMap.range l)
    (h : IsWeaklyRegular R (values l)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ I)) where
  complex := complex l
  projective i := by
    rw [← exteriorResolution_complex l h]
    exact (exteriorResolution l h).projective i
  π := chainAug I l (mem_of_range l I hi)
  quasiIso := ⟨fun i => by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      refine ⟨?_, ?_⟩
      · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        change Function.Exact ((complex l).d 1 0).hom ((chainAug I l (mem_of_range l I hi)).f 0).hom
        rw [chainAug_zero,differential]
        exact exact_degreeZero I l hi
      · change Epi ((chainAug I l (mem_of_range l I hi)).f 0)
        rw [chainAug_zero]
        exact (ModuleCat.epi_iff_surjective _).mpr (degreeZeroAug_surj _)
    | succ i =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [← exteriorResolution_complex l h]
        exact (exteriorResolution l h).complex_exactAt_succ i
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

def canonicalResolution (h : IsWeaklyRegular R (values l)) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ coordIdeal l)) :=
  canonicalResolutionOfIdeal l (coordIdeal l) (coordIdeal_range l) h

theorem canonicalResolutionOfIdeal_aug_scalar (I : Ideal R)
    (hi : (I : Submodule R R) = LinearMap.range l)
    (h : IsWeaklyRegular R (values l)) (r : R) :
    (canonicalResolutionOfIdeal l I hi h).π.f 0 (scalarGradeMap (V:=Fin n → R) r) =
      Ideal.Quotient.mk I r := by
  change (chainAug I l (mem_of_range l I hi)).f 0 _ = _
  rw [chainAug_zero]
  exact degreeZeroAug_scalar _ r

theorem canonicalResolution_aug_scalar (h : IsWeaklyRegular R (values l)) (r : R) :
    (canonicalResolution l h).π.f 0 (scalarGradeMap (V:=Fin n → R) r) =
      Ideal.Quotient.mk (coordIdeal l) r := by
  exact canonicalResolutionOfIdeal_aug_scalar l (coordIdeal l) (coordIdeal_range l) h r

end Coordinates

section Torus

open GLCTorusConormal GLCTorusRegularCoordinates GLCKoszulIteration

variable (k : Type u) [Field k] (n : ℕ)

theorem torusIdeal_eq : coordIdeal (scalarFunctional k n) = ideal k n := by
  unfold coordIdeal
  rw [torus_values]
  have h := coords_span k n
  rw [Ideal.smul_eq_mul,Ideal.mul_top] at h
  exact h

theorem torusIdeal_range :
    (ideal k n : Submodule (A k n) (A k n)) = LinearMap.range (scalarFunctional k n) := by
  rw [← torusIdeal_eq,coordIdeal_range]

def torusCanonicalResolution : ProjectiveResolution (torusResidue k n) :=
  canonicalResolutionOfIdeal (scalarFunctional k n) (ideal k n) (torusIdeal_range k n)
    (torus_values_regular k n)

theorem torusCanonical_scalar (r : A k n) :
    (torusCanonicalResolution k n).π.f 0 (scalarGradeMap (V:=Vectors k n) r) =
      Ideal.Quotient.mk (ideal k n) r :=
  canonicalResolutionOfIdeal_aug_scalar _ _ (torusIdeal_range k n) (torus_values_regular k n) r

theorem torusCanonical_unit :
    (torusCanonicalResolution k n).π.f 0 (scalarGradeMap (V:=Vectors k n) 1) = (1 : Residue k n) := by
  rw [torusCanonical_scalar,map_one]

theorem torusCanonical_reduced (i : ℕ) :
    (GLCExteriorReduction.F (torusResidue k n)).map ((torusCanonicalResolution k n).complex.d (i+1) i) = 0 :=
  GLCExteriorReduction.reduced_diff _ _ (GLCExteriorReduction.functional_kills k n) i

/-- The augmentation on the actual DG exterior model is multiplicative.
The ungraded algebra map commutes with the differential to zero, and the
positive-degree part maps to zero. -/
theorem torusAug_D (x : E (A k n) (Vectors k n)) :
    augmentation (ideal k n) (D (scalarFunctional k n) x) = 0 :=
  augmentation_D _ _ (fun v => mem_of_range _ _ (torusIdeal_range k n) v) x

/-- Actual Tor computed with the canonical augmentation, rather than an
abstractly transported augmentation. -/
def torusCanonicalTor (i : ℕ) :
    ((Tor (ModuleCat.{u} (A k n)) i).obj (torusResidue k n)).obj (torusResidue k n) ≅
      (ModuleCat.restrictScalars (algebraMap (A k n) (Residue k n))).obj
        (ModuleCat.of (Residue k n) (grade (Residue k n) (Fin n → Residue k n) i)) :=
  GLCExteriorReduction.actualTorExterior _ _ (GLCExteriorReduction.functional_kills k n)
    (torusCanonicalResolution k n) rfl i ≪≫ coordinateBaseChangeModule (A k n) (Residue k n) n i

/-- Read actual Tor through the canonically augmented exterior
resolution into the residue tensor, before exterior base change. -/
def torusCanonicalTensor (i : ℕ) :
    ((Tor (ModuleCat.{u} (A k n)) i).obj (torusResidue k n)).obj (torusResidue k n) ≅
      ModuleCat.of (A k n) (Residue k n ⊗[A k n] grade (A k n) (Vectors k n) i) :=
  GLCExteriorReduction.actualTorExterior _ _ (GLCExteriorReduction.functional_kills k n)
    (torusCanonicalResolution k n) rfl i

abbrev T (i : ℕ) := ((Tor (ModuleCat.{u} (A k n)) i).obj (torusResidue k n)).obj (torusResidue k n)

abbrev RT (i : ℕ) := Residue k n ⊗[A k n] grade (A k n) (Vectors k n) i

def tensorRead (i : ℕ) : T k n i → RT k n i :=
  (torusCanonicalTensor k n i).hom

def tensorWrite (i : ℕ) : RT k n i → T k n i :=
  (torusCanonicalTensor k n i).inv

theorem read_write (i : ℕ) (x : RT k n i) :
    tensorRead k n i (tensorWrite k n i x) = x := by
  change ((torusCanonicalTensor k n i).inv ≫ (torusCanonicalTensor k n i).hom) x = x
  rw [Iso.inv_hom_id]; rfl

theorem write_read (i : ℕ) (x : T k n i) :
    tensorWrite k n i (tensorRead k n i x) = x := by
  change ((torusCanonicalTensor k n i).hom ≫ (torusCanonicalTensor k n i).inv) x = x
  rw [Iso.hom_inv_id]; rfl

theorem tensorRead_injective (i : ℕ) : Function.Injective (tensorRead k n i) :=
  (show Function.LeftInverse (tensorWrite k n i) (tensorRead k n i) from write_read k n i).injective

/-- The explicit product on the actual Tor modules obtained from the
canonically augmented exterior resolution. This is a constructed model
product; no equality to an independent derived multiplication is presumed. -/
def torProduct {i j : ℕ} (x : T k n i) (y : T k n j) : T k n (i+j) :=
  tensorWrite k n (i+j) (tensorGradeMul (A k n) (Residue k n) (Vectors k n)
    (tensorRead k n i x) (tensorRead k n j y))

theorem torProduct_read {i j : ℕ} (x : T k n i) (y : T k n j) :
    tensorRead k n (i+j) (torProduct k n x y) =
      tensorGradeMul (A k n) (Residue k n) (Vectors k n) (tensorRead k n i x) (tensorRead k n j y) :=
  read_write _ _ _ _

theorem torProduct_pure {i j : ℕ} (s t : Residue k n)
    (x : grade (A k n) (Vectors k n) i) (y : grade (A k n) (Vectors k n) j) :
    torProduct k n (tensorWrite k n i (s ⊗ₜ[A k n] x)) (tensorWrite k n j (t ⊗ₜ[A k n] y)) =
      tensorWrite k n (i+j) ((s*t) ⊗ₜ[A k n] gradeMul x y) := by
  unfold torProduct
  rw [read_write,read_write,tensorGradeMul_tmul]

def torReindex {i j : ℕ} (h : i = j) (x : T k n i) : T k n j :=
  cast (congrArg (fun d => ↥(T k n d)) h) x

theorem torReindex_read {i j : ℕ} (h : i = j) (x : T k n i) :
    tensorRead k n j (torReindex k n h x) =
      reindex (A k n) (Residue k n) (Vectors k n) h (tensorRead k n i x) := by
  cases h
  rfl

theorem torProduct_assoc {i j m : ℕ} (x : T k n i) (y : T k n j) (z : T k n m) :
    torReindex k n (Nat.add_assoc i j m) (torProduct k n (torProduct k n x y) z) =
      torProduct k n x (torProduct k n y z) := by
  apply tensorRead_injective
  rw [torReindex_read,torProduct_read,torProduct_read,torProduct_read,torProduct_read]
  exact tensorGradeMul_assoc _ _ _ _ _ _

def torUnit : T k n 0 :=
  tensorWrite k n 0 (tensorUnit (A k n) (Residue k n) (Vectors k n))

theorem torUnit_read : tensorRead k n 0 (torUnit k n) =
    tensorUnit (A k n) (Residue k n) (Vectors k n) := read_write _ _ _ _

theorem torProduct_left_unit {i : ℕ} (x : T k n i) :
    torReindex k n (Nat.zero_add i) (torProduct k n (torUnit k n) x) = x := by
  apply tensorRead_injective
  rw [torReindex_read,torProduct_read,torUnit_read]
  exact tensorGradeMul_left_unit _ _ _ _

theorem torProduct_right_unit {i : ℕ} (x : T k n i) :
    torReindex k n (Nat.add_zero i) (torProduct k n x (torUnit k n)) = x := by
  apply tensorRead_injective
  rw [torReindex_read,torProduct_read,torUnit_read]
  exact tensorGradeMul_right_unit _ _ _ _

def torGenerator (j : Fin n) : T k n 1 :=
  tensorWrite k n 1 ((1 : Residue k n) ⊗ₜ[A k n] degreeOne (A k n) (Vectors k n) (axisVector k n j))

theorem torGenerator_anticomm (i j : Fin n) :
    torProduct k n (torGenerator k n i) (torGenerator k n j) +
      torProduct k n (torGenerator k n j) (torGenerator k n i) = 0 := by
  apply tensorRead_injective k n 2
  change (torusCanonicalTensor k n 2).hom (_+_) = (torusCanonicalTensor k n 2).hom 0
  rw [map_add,map_zero]
  change tensorRead k n (1+1) (torProduct k n (torGenerator k n i) (torGenerator k n j)) +
    tensorRead k n (1+1) (torProduct k n (torGenerator k n j) (torGenerator k n i)) = 0
  rw [torProduct_read,torProduct_read,torGenerator,torGenerator,read_write,read_write]
  exact tensorGradeMul_anticomm _ _ _ _ _ _ _

theorem torGenerator_square (i : Fin n) :
    torProduct k n (torGenerator k n i) (torGenerator k n i) = 0 := by
  apply tensorRead_injective k n 2
  change tensorRead k n (1+1) (torProduct k n (torGenerator k n i) (torGenerator k n i)) =
    (torusCanonicalTensor k n 2).hom 0
  rw [map_zero,torProduct_read,torGenerator,read_write]
  exact tensorGradeMul_square _ _ _ _ _

set_option maxHeartbeats 3000000 in
theorem torGenerator_nonzero (j : Fin n) : torGenerator k n j ≠ 0 := by
  intro h
  have e := congrArg (tensorRead k n 1) h
  change tensorRead k n 1 (tensorWrite k n 1 _) = (torusCanonicalTensor k n 1).hom 0 at e
  rw [read_write,map_zero] at e
  have ee := congrArg (gradeBaseChange (A k n) (Residue k n) (Vectors k n) 1) e
  rw [map_zero] at ee
  have ez := congrArg Subtype.val ee
  change (gradeBaseChange (A k n) (Residue k n) (Vectors k n) 1
    ((1 : Residue k n) ⊗ₜ[A k n] degreeOne (A k n) (Vectors k n) (axisVector k n j)) :
      New (A k n) (Residue k n) (Vectors k n)) = 0 at ez
  rw [gradeBaseChange_read,one_smul] at ez
  change oldMap (A k n) (Residue k n) (Vectors k n) (ι (A k n) (axisVector k n j)) = 0 at ez
  rw [oldMap_ι] at ez
  have ev := (ι_eq_zero_iff (R:=Residue k n) _).mp ez
  let q : Residue k n ⊗[A k n] Vectors k n ≃ₗ[Residue k n] (Fin n → Residue k n) :=
    TensorProduct.piScalarRight (A k n) (Residue k n) (Residue k n) (Fin n)
  have ev' : q.toLinearMap ((1 : Residue k n) ⊗ₜ[A k n] Pi.single j 1) = q.toLinearMap 0 :=
    congrArg q.toLinearMap ev
  rw [map_zero] at ev'
  have eq : (Pi.single j (1 : Residue k n) : Fin n → Residue k n) = 0 :=
    (coordinate_vector (A k n) (Residue k n) n 1 j).symm.trans ev'
  exact residue_one_nonzero k n (by simpa using congrFun eq j)

end Torus

/-- Even the degenerate zero functional has exactness at the augmentation,
but without regularity it does not resolve in positive degrees. -/
theorem zero_coordinate_exact :
    Function.Exact (diff (0 : Module.Dual ℚ (Fin 1 → ℚ)) 0)
      (degreeZeroAug (coordIdeal (0 : Module.Dual ℚ (Fin 1 → ℚ)))) :=
  coord_aug_exact _

end
end GLCExteriorAugmentation
