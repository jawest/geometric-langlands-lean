import GLCExteriorComplex

/-! Actual reduced differentials of the exterior contraction complex.
The coefficient module need not be flat, free, or a field. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Pointwise TensorProduct
open ExteriorAlgebra GLCKoszulExterior GLCExteriorSplit GLCExteriorComplex
namespace GLCExteriorReduction
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R : Type u} [CommRing R] {V : Type u} [AddCommGroup V] [Module R V]

def wedge (v : V) (i : ℕ) : grade R V i →ₗ[R] grade R V (i+1) :=
  ((LinearMap.mulLeft R (ι R v)).comp (Submodule.subtype _)).codRestrict _
    (fun x => wedge_grade v x.property)

theorem wedge_apply (v : V) (i : ℕ) (x : grade R V i) :
    (wedge v i x : E R V) = ι R v * x := rfl

def predDiff (l : Module.Dual R V) (i : ℕ) (x : grade R V i) : grade R V i.pred :=
  ⟨D l x,(D_grade l x.property).1⟩

theorem predDiff_zero (l : Module.Dual R V) (x : grade R V 0) :
    predDiff l 0 x = 0 := Subtype.ext ((D_grade l x.property).2 rfl)

theorem predDiff_succ (l : Module.Dual R V) (i : ℕ) (x : grade R V (i+1)) :
    predDiff l (i+1) x = diff l i x := rfl

theorem predDiff_add (l : Module.Dual R V) (i : ℕ) (x y : grade R V i) :
    predDiff l i (x+y) = predDiff l i x + predDiff l i y :=
  Subtype.ext (map_add (D l) _ _)

theorem diff_wedge_zero (l : Module.Dual R V) (v : V) (x : grade R V 0) :
    diff l 0 (wedge v 0 x) = l v • x := by
  apply Subtype.ext
  change D l (ι R v * x) = l v • (x:E R V)
  rw [D_insert,(D_grade l x.property).2 rfl,mul_zero,sub_zero]

theorem diff_wedge_succ (l : Module.Dual R V) (v : V) (i : ℕ) (x : grade R V (i+1)) :
    diff l (i+1) (wedge v (i+1) x) =
      l v • x - wedge v i (diff l i x) :=
  Subtype.ext (D_insert l v x)

/-- The scalar tensor is exactly the coefficient module. -/
def scalarTensor (B : ModuleCat.{u} R) : (B ⊗[R] grade R V 0) ≃ₗ[R] B :=
  TensorProduct.congr (LinearEquiv.refl R B) (scalarEquiv (V:=V)) ≪≫ₗ
    TensorProduct.rid R B

theorem scalarTensor_tmul (B : ModuleCat.{u} R) (b : B) (r : R) :
    scalarTensor (V:=V) B (b ⊗ₜ[R] scalarGradeMap (V:=V) r) = r • b := by
  rw [scalarTensor,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,TensorProduct.rid_tmul]
  change scalarRead (scalarGradeMap (V:=V) r) • b = _
  rw [scalarRead_write]

section ZeroComplex

open HomologicalComplex

abbrev Ch (R : Type u) [CommRing R] := ChainComplex (ModuleCat.{u} R) ℕ

theorem out_zero (C : Ch R) (h : ∀ i, C.d (i+1) i = 0) (i : ℕ) :
    C.d i i.pred = 0 := by
  cases i with
  | zero => exact C.shape _ _ (by simp)
  | succ i => exact h i

def zeroHomology (C : Ch R) (h : ∀ i, C.d (i+1) i = 0) (i : ℕ) :
    C.homology i ≅ C.X i :=
  C.homologyIsoSc' (i+1) i i.pred (by simp) (by cases i <;> simp) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros (C.sc' (i+1) i i.pred) (h i) (out_zero C h i)).homologyIso

theorem zeroHomology_natural {C L : Ch R} (g : C ⟶ L)
    (hC : ∀ i, C.d (i+1) i = 0) (hL : ∀ i, L.d (i+1) i = 0) (i : ℕ) :
    homologyMap g i ≫ (zeroHomology L hL i).hom =
      (zeroHomology C hC i).hom ≫ g.f i := by
  let t := (shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ) (i+1) i i.pred).map g
  let eC := C.homologyIsoSc' (i+1) i i.pred (by simp) (by cases i <;> simp)
  let eL := L.homologyIsoSc' (i+1) i i.pred (by simp) (by cases i <;> simp)
  have step : homologyMap g i ≫ eL.hom = eC.hom ≫ ShortComplex.homologyMap t :=
    (homologyFunctorIso' (ModuleCat.{u} R) (ComplexShape.down ℕ) (i+1) i i.pred
      (by simp) (by cases i <;> simp)).hom.naturality g
  let jC := (ShortComplex.LeftHomologyData.ofZeros (C.sc' (i+1) i i.pred)
    (hC i) (out_zero C hC i)).homologyIso
  let jL := (ShortComplex.LeftHomologyData.ofZeros (L.sc' (i+1) i i.pred)
    (hL i) (out_zero L hL i)).homologyIso
  change homologyMap g i ≫ eL.hom ≫ jL.hom = (eC.hom ≫ jC.hom) ≫ g.f i
  rw [← Category.assoc,step,Category.assoc,Category.assoc]
  exact congrArg (eC.hom ≫ ·) (ShortComplex.LeftHomologyMapData.homologyMap_comm t
    (ShortComplex.LeftHomologyMapData.ofZeros t (hC i) (out_zero C hC i) (hL i) (out_zero L hL i)))

end ZeroComplex

section Coefficients
variable (B : ModuleCat.{u} R) (l : Module.Dual R V)
variable (hB : ∀ v : V, ∀ b : B, l v • b = 0)
include hB

/-- Every pure tensor with a contracted homogeneous exterior element
vanishes, in the actual tensor of the homogeneous component. -/
theorem predDiff_tmul_zero (i : ℕ) (x : grade R V i) (b : B) :
    b ⊗ₜ[R] predDiff l i x = 0 := by
  obtain ⟨x,hx⟩ := x
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [predDiff_zero,TensorProduct.tmul_zero]
  | add x y p hx hy ix iy =>
    change b ⊗ₜ[R] predDiff l p (⟨x,hx⟩ + ⟨y,hy⟩) = 0
    rw [predDiff_add,TensorProduct.tmul_add,ix,iy,add_zero]
  | mem_mul m hm p x hx ih =>
    obtain ⟨v,rfl⟩ := hm
    cases p with
    | zero =>
      change b ⊗ₜ[R] diff l 0 (wedge v 0 ⟨x,hx⟩) = 0
      rw [diff_wedge_zero, ← TensorProduct.smul_tmul,hB,TensorProduct.zero_tmul]
    | succ i =>
      change b ⊗ₜ[R] diff l (i+1) (wedge v (i+1) ⟨x,hx⟩) = 0
      rw [diff_wedge_succ,TensorProduct.tmul_sub, ← TensorProduct.smul_tmul,hB,
        TensorProduct.zero_tmul]
      have he := congrArg (TensorProduct.map (LinearMap.id : B →ₗ[R] B) (wedge v i)) ih
      rw [TensorProduct.map_tmul,LinearMap.id_apply,map_zero] at he
      change b ⊗ₜ[R] wedge v i (diff l i ⟨x,hx⟩) = 0 at he
      rw [he]
      exact sub_self _

theorem diff_tmul_zero (i : ℕ) (x : grade R V (i+1)) (b : B) :
    b ⊗ₜ[R] diff l i x = 0 := predDiff_tmul_zero B l hB _ x b

abbrev F := (tensoringLeft (ModuleCat.{u} R)).obj B

theorem reduced_diff (i : ℕ) :
    (F B).map ((complex l).d (i+1) i) = 0 := by
  rw [differential]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  change (B ◁ ModuleCat.ofHom (diff l i)) (b ⊗ₜ[R] x) = 0
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  exact diff_tmul_zero B l hB i x b

omit hB in
/-- Actual Tor of a resolution whose reduced differential is zero. -/
def torReduced {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (hP : ∀ i, (F B).map (P.complex.d (i+1) i) = 0) (i : ℕ) :
    ((Tor (ModuleCat.{u} R) i).obj B).obj M ≅ (F B).obj (P.complex.X i) :=
  P.isoLeftDerivedObj (F B) i ≪≫
    zeroHomology (((F B).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) hP i

omit hB in
theorem torReduced_natural {M N : ModuleCat.{u} R} (f : B ⟶ N)
    (P : ProjectiveResolution M)
    (hP : ∀ i, (F B).map (P.complex.d (i+1) i) = 0)
    (hQ : ∀ i, (F N).map (P.complex.d (i+1) i) = 0) (i : ℕ) :
    ((Tor (ModuleCat.{u} R) i).map f).app M ≫ (torReduced N P hQ i).hom =
      (torReduced B P hP i).hom ≫ (f ▷ P.complex.X i) := by
  let g := (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} R)).map f)
    (ComplexShape.down ℕ)).app P.complex
  let eB := P.isoLeftDerivedObj (F B) i
  let eN := P.isoLeftDerivedObj (F N) i
  let zB := zeroHomology (((F B).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) hP i
  let zN := zeroHomology (((F N).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) hQ i
  change ((Tor (ModuleCat.{u} R) i).map f).app M ≫ (eN.hom ≫ zN.hom) =
    (eB.hom ≫ zB.hom) ≫ g.f i
  have he : ((Tor (ModuleCat.{u} R) i).map f).app M =
      eB.hom ≫ HomologicalComplex.homologyMap g i ≫ eN.inv :=
    P.leftDerived_app_eq ((tensoringLeft (ModuleCat.{u} R)).map f) i
  rw [he]
  change (eB.hom ≫ HomologicalComplex.homologyMap g i ≫ eN.inv) ≫
    (eN.hom ≫ zN.hom) = _
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [zeroHomology_natural g hP hQ i]

/-- If an actual projective resolution has the exterior contraction
complex as underlying complex, tensoring with killed coefficients has
zero differentials, and its actual Tor is the tensor of the exterior term. -/
def actualTorExterior {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (hp : P.complex = complex l) (i : ℕ) :
    ((Tor (ModuleCat.{u} R) i).obj B).obj M ≅
      ModuleCat.of R (B ⊗[R] grade R V i) :=
  torReduced B P (fun j => by rw [hp]; exact reduced_diff B l hB j) i ≪≫
    (F B).mapIso (eqToIso (congrArg (fun C : Ch R => C.X i) hp))


/-- The exterior-term readout is natural in the killed coefficient module,
with the actual map on Mathlib Tor and the usual tensor map. -/
theorem actualTorExterior_natural {M N : ModuleCat.{u} R} (f : B ⟶ N)
    (hN : ∀ v : V, ∀ b : N, l v • b = 0)
    (P : ProjectiveResolution M) (hp : P.complex = complex l) (i : ℕ) :
    ((Tor (ModuleCat.{u} R) i).map f).app M ≫ (actualTorExterior N l hN P hp i).hom =
      (actualTorExterior B l hB P hp i).hom ≫ (f ▷ Obj R V i) := by
  let e := eqToIso (congrArg (fun C : Ch R => C.X i) hp)
  let hP : ∀ j, (F B).map (P.complex.d (j+1) j) = 0 :=
    fun j => by rw [hp]; exact reduced_diff B l hB j
  let hQ : ∀ j, (F N).map (P.complex.d (j+1) j) = 0 :=
    fun j => by rw [hp]; exact reduced_diff N l hN j
  change ((Tor (ModuleCat.{u} R) i).map f).app M ≫
    ((torReduced N P hQ i).hom ≫ (F N).map e.hom) =
    ((torReduced B P hP i).hom ≫ (F B).map e.hom) ≫ (f ▷ Obj R V i)
  rw [← Category.assoc,torReduced_natural B f P hP hQ i,Category.assoc,Category.assoc]
  exact congrArg ((torReduced B P hP i).hom ≫ ·)
    (((tensoringLeft (ModuleCat.{u} R)).map f).naturality e.hom).symm


omit hB in
theorem killed_of_first_zero (h : (F B).map ((complex l).d 1 0) = 0)
    (v : V) (b : B) : l v • b = 0 := by
  let x := wedge v 0 (scalarGradeMap (V:=V) (1:R))
  have he := congrArg (fun f : (F B).obj ((complex l).X 1) ⟶
      (F B).obj ((complex l).X 0) => f (b ⊗ₜ[R] x)) h
  rw [differential] at he
  change (B ◁ ModuleCat.ofHom (diff l 0)) (b ⊗ₜ[R] x) = 0 at he
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at he
  change b ⊗ₜ[R] diff l 0 (wedge v 0 (scalarGradeMap (V:=V) (1:R))) = 0 at he
  rw [diff_wedge_zero, ← map_smul, smul_eq_mul,mul_one] at he
  have hh := congrArg (scalarTensor (V:=V) B) he
  rw [scalarTensor_tmul,map_zero] at hh
  exact hh

omit hB in
theorem first_zero_iff :
    (F B).map ((complex l).d 1 0) = 0 ↔ ∀ v : V, ∀ b : B, l v • b = 0 :=
  ⟨killed_of_first_zero B l, fun h => reduced_diff B l h 0⟩

omit hB in
theorem all_zero_iff :
    (∀ i, (F B).map ((complex l).d (i+1) i) = 0) ↔ ∀ v : V, ∀ b : B, l v • b = 0 :=
  ⟨fun h => killed_of_first_zero B l (h 0), reduced_diff B l⟩

end Coefficients

section Torus
open GLCTorusFrame GLCTorusConormal GLCTorusRegularCoordinates GLCKoszulIteration

variable (k : Type u) [Field k] (n : ℕ)

theorem functional_mem_ideal (v : Vectors k n) :
    scalarFunctional k n v ∈ ideal k n := by
  unfold scalarFunctional
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i hi
  change coord k n i * v i ∈ ideal k n
  exact Ideal.mul_mem_right _ _ (equation k n (axis i)).property

theorem functional_kills (v : Vectors k n) (b : torusResidue k n) :
    scalarFunctional k n v • b = 0 := by
  change Ideal.Quotient.mk (ideal k n) (scalarFunctional k n v) * b = 0
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (functional_mem_ideal k n v),zero_mul]

/-- Actual Laurent augmentation Tor in every degree identified with the
residue tensor of the actual exterior-power module. -/
def torusTorExterior (i : ℕ) :
    ((Tor (ModuleCat.{u} (A k n)) i).obj (torusResidue k n)).obj (torusResidue k n) ≅
      ModuleCat.of (A k n) (torusResidue k n ⊗[A k n] grade (A k n) (Vectors k n) i) :=
  actualTorExterior (torusResidue k n) (scalarFunctional k n) (functional_kills k n)
    (GLCExteriorComplex.torusResolution k n) (GLCExteriorComplex.torusResolution_complex k n) i

def torusTorZero :
    ((Tor (ModuleCat.{u} (A k n)) 0).obj (torusResidue k n)).obj (torusResidue k n) ≅ torusResidue k n :=
  torusTorExterior k n 0 ≪≫ (scalarTensor (V:=Vectors k n) (torusResidue k n)).toModuleIso

theorem actual_torus_reduced (i : ℕ) :
    (F (torusResidue k n)).map ((GLCExteriorComplex.torusResolution k n).complex.d (i+1) i) = 0 := by
  rw [GLCExteriorComplex.torusResolution_complex]
  exact reduced_diff (torusResidue k n) (scalarFunctional k n) (functional_kills k n) i

end Torus

/-- Nonzero coefficients cannot silently be treated as killed:
contraction at the unit on a free rank-one vector has a nonzero reduced
first differential. -/
theorem rational_unit_nonzero :
    (F (ModuleCat.of ℚ ℚ)).map ((complex (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).d 1 0) ≠ 0 := by
  intro h
  have e := (first_zero_iff (ModuleCat.of ℚ ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).1 h 1 1
  change (1:ℚ) • (1:ℚ) = 0 at e
  rw [one_smul] at e
  exact one_ne_zero e

end
end GLCExteriorReduction
