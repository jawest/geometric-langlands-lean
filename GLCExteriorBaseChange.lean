import GLCExteriorReduction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Exterior algebra commutes with arbitrary extension of scalars.
The proof uses the actual universal properties, not a dimension argument. -/
open scoped TensorProduct
open ExteriorAlgebra
namespace GLCExteriorBaseChange
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable (R S V : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V]

abbrev Old := ExteriorAlgebra R V
abbrev New := ExteriorAlgebra S (S ⊗[R] V)
abbrev BC := S ⊗[R] Old R V

local instance newAlgebra : Algebra R (New R S V) :=
  Algebra.compHom _ (algebraMap R S)

local instance newTower : IsScalarTower R S (New R S V) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def generators : V →ₗ[R] New R S V :=
  ((ι S : (S ⊗[R] V) →ₗ[S] New R S V).restrictScalars R).comp
    (TensorProduct.mk R S V 1)

theorem generators_apply (v : V) :
    generators R S V v = ι S ((1:S) ⊗ₜ[R] v) := rfl

def oldMap : Old R V →ₐ[R] New R S V :=
  ExteriorAlgebra.lift R ⟨generators R S V, fun _ => ι_sq_zero _⟩

theorem oldMap_ι (v : V) :
    oldMap R S V (ι R v) = ι S ((1:S) ⊗ₜ[R] v) :=
  ExteriorAlgebra.lift_ι_apply R (generators R S V) _ v

def forward : BC R S V →ₐ[S] New R S V :=
  Algebra.TensorProduct.lift (Algebra.ofId S (New R S V)) (oldMap R S V)
    (fun s x => Algebra.commutes s (oldMap R S V x))

theorem forward_tmul (s : S) (x : Old R V) :
    forward R S V (s ⊗ₜ[R] x) = s • oldMap R S V x := by
  rw [forward,Algebra.TensorProduct.lift_tmul]
  exact (Algebra.smul_def s _).symm

theorem forward_generator (s : S) (v : V) :
    forward R S V (s ⊗ₜ[R] ι R v) = ι S (s ⊗ₜ[R] v) := by
  rw [forward_tmul,oldMap_ι,← map_smul]
  congr 1
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def inverseGenerators : S ⊗[R] V →ₗ[S] BC R S V :=
  (ι R : V →ₗ[R] Old R V).baseChange S

theorem inverseGenerators_tmul (s : S) (v : V) :
    inverseGenerators R S V (s ⊗ₜ[R] v) = s ⊗ₜ[R] ι R v := rfl

theorem inverseGenerators_anticomm (x y : S ⊗[R] V) :
    inverseGenerators R S V x * inverseGenerators R S V y +
      inverseGenerators R S V y * inverseGenerators R S V x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_mul,mul_zero,add_zero]
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero,zero_mul,mul_zero,add_zero]
    | tmul t w =>
      rw [inverseGenerators_tmul,inverseGenerators_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm t s,← TensorProduct.tmul_add,ι_add_mul_swap,TensorProduct.tmul_zero]
    | add y z hy hz =>
      rw [map_add,mul_add,add_mul]
      calc _ = (inverseGenerators R S V (s ⊗ₜ[R] v) * inverseGenerators R S V y +
          inverseGenerators R S V y * inverseGenerators R S V (s ⊗ₜ[R] v)) +
        (inverseGenerators R S V (s ⊗ₜ[R] v) * inverseGenerators R S V z +
          inverseGenerators R S V z * inverseGenerators R S V (s ⊗ₜ[R] v)) := by abel
           _ = 0 := by rw [hy,hz,add_zero]
  | add x z hx hz =>
    rw [map_add,add_mul,mul_add]
    calc _ = (inverseGenerators R S V x * inverseGenerators R S V y +
          inverseGenerators R S V y * inverseGenerators R S V x) +
        (inverseGenerators R S V z * inverseGenerators R S V y +
          inverseGenerators R S V y * inverseGenerators R S V z) := by abel
         _ = 0 := by rw [hx,hz,add_zero]

theorem inverseGenerators_sq (x : S ⊗[R] V) :
    inverseGenerators R S V x * inverseGenerators R S V x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_mul]
  | tmul s v =>
    rw [inverseGenerators_tmul,Algebra.TensorProduct.tmul_mul_tmul,ι_sq_zero,TensorProduct.tmul_zero]
  | add x y hx hy =>
    rw [map_add,add_mul,mul_add,mul_add,hx,hy,zero_add,add_zero]
    exact inverseGenerators_anticomm R S V x y

def backward : New R S V →ₐ[S] BC R S V :=
  ExteriorAlgebra.lift S ⟨inverseGenerators R S V,inverseGenerators_sq R S V⟩

theorem backward_ι (x : S ⊗[R] V) :
    backward R S V (ι S x) = inverseGenerators R S V x :=
  ExteriorAlgebra.lift_ι_apply S (inverseGenerators R S V) _ x

theorem backward_generator (s : S) (v : V) :
    backward R S V (ι S (s ⊗ₜ[R] v)) = s ⊗ₜ[R] ι R v := by
  rw [backward_ι,inverseGenerators_tmul]

theorem forward_backward :
    (forward R S V).comp (backward R S V) = AlgHom.id S (New R S V) := by
  apply ExteriorAlgebra.hom_ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro s v
  change forward R S V (backward R S V (ι S (s ⊗ₜ[R] v))) = ι S (s ⊗ₜ[R] v)
  rw [backward_generator,forward_generator]

theorem backward_old :
    ((backward R S V).restrictScalars R).comp (oldMap R S V) =
      Algebra.TensorProduct.includeRight := by
  apply ExteriorAlgebra.hom_ext
  ext v
  change backward R S V (oldMap R S V (ι R v)) = (1:S) ⊗ₜ[R] ι R v
  rw [oldMap_ι,backward_generator]

theorem backward_forward :
    (backward R S V).comp (forward R S V) = AlgHom.id S (BC R S V) := by
  apply Algebra.TensorProduct.ext'
  intro s x
  change backward R S V (forward R S V (s ⊗ₜ[R] x)) = s ⊗ₜ[R] x
  rw [forward_tmul, map_smul]
  have h := AlgHom.congr_fun (backward_old R S V) x
  change backward R S V (oldMap R S V x) = (1:S) ⊗ₜ[R] x at h
  rw [h,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

/-- Actual algebra equivalence, with no flatness or freeness hypotheses. -/
def baseChange : BC R S V ≃ₐ[S] New R S V :=
  AlgEquiv.ofAlgHom (forward R S V) (backward R S V)
    (forward_backward R S V) (backward_forward R S V)

theorem baseChange_generator (s : S) (v : V) :
    baseChange R S V (s ⊗ₜ[R] ι R v) = ι S (s ⊗ₜ[R] v) :=
  forward_generator R S V s v

theorem baseChange_symm_generator (s : S) (v : V) :
    (baseChange R S V).symm (ι S (s ⊗ₜ[R] v)) = s ⊗ₜ[R] ι R v :=
  backward_generator R S V s v

section Graded

open GLCExteriorSplit GLCKoszulExterior GLCExteriorReduction

/-- Actual old exterior powers extend into the corresponding new power. -/
theorem oldMap_grade {i : ℕ} {x : Old R V} (hx : x ∈ ⋀[R]^i V) :
    oldMap R S V x ∈ ⋀[S]^i (S ⊗[R] V) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes]
    change algebraMap S (New R S V) (algebraMap R S r) ∈ _
    rw [exteriorPower,pow_zero]
    exact ⟨algebraMap R S r, by rw [LinearMap.toSpanSingleton_apply]; exact (Algebra.algebraMap_eq_smul_one (algebraMap R S r)).symm⟩
  | add x y p hx hy ix iy =>
    rw [map_add]
    exact Submodule.add_mem _ ix iy
  | mem_mul m hm p x hx ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [map_mul,oldMap_ι]
    exact wedge_grade _ ih

def gradeIncl (i : ℕ) : S ⊗[R] grade R V i →ₗ[S] BC R S V :=
  (Submodule.subtype (⋀[R]^i V)).baseChange S

theorem gradeIncl_tmul (i : ℕ) (s : S) (x : grade R V i) :
    gradeIncl R S V i (s ⊗ₜ[R] x) = s ⊗ₜ[R] (x:Old R V) := rfl

def gradeProj (i : ℕ) : Old R V →ₗ[R] grade R V i :=
  (DFinsupp.lapply i).comp (DirectSum.decomposeAlgEquiv (fun j : ℕ => ⋀[R]^j V)).toLinearMap

theorem gradeProj_incl (i : ℕ) (x : grade R V i) : gradeProj R V i x = x := by
  change (DirectSum.decompose (fun j : ℕ => ⋀[R]^j V) (x:Old R V)) i = x
  rw [DirectSum.decompose_coe,DirectSum.of_eq_same]

def gradeRead (i : ℕ) : BC R S V →ₗ[S] S ⊗[R] grade R V i :=
  (gradeProj R V i).baseChange S

theorem gradeRead_incl (i : ℕ) (x : S ⊗[R] grade R V i) :
    gradeRead R S V i (gradeIncl R S V i x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul s x =>
    rw [gradeIncl_tmul,gradeRead,LinearMap.baseChange_tmul,gradeProj_incl]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem gradeIncl_injective (i : ℕ) : Function.Injective (gradeIncl R S V i) :=
  (show Function.LeftInverse (gradeRead R S V i) (gradeIncl R S V i) from gradeRead_incl R S V i).injective

theorem forward_grade (i : ℕ) (x : S ⊗[R] grade R V i) :
    forward R S V (gradeIncl R S V i x) ∈ ⋀[S]^i (S ⊗[R] V) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | tmul s x =>
    rw [gradeIncl_tmul,forward_tmul]
    exact Submodule.smul_mem _ _ (oldMap_grade R S V x.property)
  | add x y hx hy =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ hx hy

theorem gradeIncl_wedge (v : V) (i : ℕ) (x : S ⊗[R] grade R V i) (s : S) :
    (s ⊗ₜ[R] ι R v) * gradeIncl R S V i x =
      gradeIncl R S V (i+1) (s • (wedge v i).baseChange S x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,mul_zero,smul_zero,map_zero]
  | tmul t x =>
    rw [gradeIncl_tmul,Algebra.TensorProduct.tmul_mul_tmul,LinearMap.baseChange_tmul,
      TensorProduct.smul_tmul',smul_eq_mul,gradeIncl_tmul,wedge_apply]
  | add x y hx hy => rw [map_add,mul_add,hx,hy,map_add,smul_add,map_add]

theorem inverseGenerators_mul_range (w : S ⊗[R] V) (i : ℕ)
    (x : S ⊗[R] grade R V i) :
    inverseGenerators R S V w * gradeIncl R S V i x ∈ LinearMap.range (gradeIncl R S V (i+1)) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero,zero_mul]; exact Submodule.zero_mem _
  | tmul s v =>
    rw [inverseGenerators_tmul,gradeIncl_wedge]
    exact LinearMap.mem_range_self _ _
  | add w z hw hz =>
    rw [map_add,add_mul]
    exact Submodule.add_mem _ hw hz

theorem backward_grade {i : ℕ} {x : New R S V} (hx : x ∈ ⋀[S]^i (S ⊗[R] V)) :
    backward R S V x ∈ LinearMap.range (gradeIncl R S V i) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap s =>
    refine ⟨s ⊗ₜ[R] GLCExteriorComplex.scalarGradeMap (V:=V) 1, ?_⟩
    rw [gradeIncl_tmul,AlgHom.commutes]
    change s ⊗ₜ[R] algebraMap R (Old R V) 1 = s ⊗ₜ[R] 1
    rw [map_one]
  | add x y p hx hy ix iy =>
    rw [map_add]
    exact Submodule.add_mem _ ix iy
  | mem_mul m hm p x hx ih =>
    obtain ⟨w,rfl⟩ := hm
    rw [map_mul,backward_ι]
    obtain ⟨z,hz⟩ := ih
    rw [← hz]
    exact inverseGenerators_mul_range R S V w p z

def forwardGrade (i : ℕ) : S ⊗[R] grade R V i →ₗ[S] grade S (S ⊗[R] V) i :=
  ((forward R S V).toLinearMap.comp (gradeIncl R S V i)).codRestrict _
    (forward_grade R S V i)

def backwardGrade (i : ℕ) : grade S (S ⊗[R] V) i →ₗ[S] S ⊗[R] grade R V i :=
  (gradeRead R S V i).comp ((backward R S V).toLinearMap.comp (Submodule.subtype _))

theorem backGrade_forward (i : ℕ) (x : S ⊗[R] grade R V i) :
    backwardGrade R S V i (forwardGrade R S V i x) = x := by
  change gradeRead R S V i (backward R S V (forward R S V (gradeIncl R S V i x))) = x
  have h := AlgHom.congr_fun (backward_forward R S V) (gradeIncl R S V i x)
  change backward R S V (forward R S V (gradeIncl R S V i x)) = gradeIncl R S V i x at h
  rw [h,gradeRead_incl]

theorem forwardGrade_back (i : ℕ) (x : grade S (S ⊗[R] V) i) :
    forwardGrade R S V i (backwardGrade R S V i x) = x := by
  obtain ⟨z,hz⟩ := backward_grade R S V x.property
  apply Subtype.ext
  change forward R S V (gradeIncl R S V i (gradeRead R S V i (backward R S V x))) = (x:New R S V)
  rw [← hz,gradeRead_incl,hz]
  exact AlgHom.congr_fun (forward_backward R S V) x

/-- Actual exterior powers commute with arbitrary scalar extension, with
explicit forward and backward maps compatible with the algebra equivalence. -/
def gradeBaseChange (i : ℕ) :
    S ⊗[R] grade R V i ≃ₗ[S] grade S (S ⊗[R] V) i :=
  LinearEquiv.ofLinear (forwardGrade R S V i) (backwardGrade R S V i)
    (LinearMap.ext (forwardGrade_back R S V i)) (LinearMap.ext (backGrade_forward R S V i))

theorem gradeBaseChange_read (i : ℕ) (s : S) (x : grade R V i) :
    (gradeBaseChange R S V i (s ⊗ₜ[R] x) : New R S V) =
      s • oldMap R S V x := forward_tmul R S V s x

/-- The graded comparison is literally the restriction of the ambient
algebra equivalence, not an independently chosen linear equivalence. -/
theorem gradeBaseChange_coe (i : ℕ) (x : S ⊗[R] grade R V i) :
    (gradeBaseChange R S V i x : New R S V) =
      baseChange R S V (gradeIncl R S V i x) := rfl

def gradeMul {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]
    {i j : ℕ} (x : grade T M i) (y : grade T M j) : grade T M (i+j) :=
  ⟨(x:ExteriorAlgebra T M) * y, by
    rw [exteriorPower,pow_add]
    exact Submodule.mul_mem_mul x.property y.property⟩

/-- A concrete product on reduced homogeneous tensors, using the ambient
exterior algebra equivalence. Its pure tensor formula is proved below. -/
def tensorGradeMul {i j : ℕ} (x : S ⊗[R] grade R V i) (y : S ⊗[R] grade R V j) :
    S ⊗[R] grade R V (i+j) :=
  (gradeBaseChange R S V (i+j)).symm
    (gradeMul (gradeBaseChange R S V i x) (gradeBaseChange R S V j y))

theorem tensorGradeMul_read {i j : ℕ} (x : S ⊗[R] grade R V i) (y : S ⊗[R] grade R V j) :
    gradeIncl R S V (i+j) (tensorGradeMul R S V x y) =
      gradeIncl R S V i x * gradeIncl R S V j y := by
  apply (baseChange R S V).injective
  rw [← gradeBaseChange_coe, tensorGradeMul, LinearEquiv.apply_symm_apply,map_mul,
    ← gradeBaseChange_coe, ← gradeBaseChange_coe]
  rfl

theorem tensorGradeMul_tmul {i j : ℕ} (s t : S) (x : grade R V i) (y : grade R V j) :
    tensorGradeMul R S V (s ⊗ₜ[R] x) (t ⊗ₜ[R] y) = (s*t) ⊗ₜ[R] gradeMul x y := by
  apply gradeIncl_injective R S V (i+j)
  rw [tensorGradeMul_read,gradeIncl_tmul,gradeIncl_tmul,gradeIncl_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  rfl

def reindex {i j : ℕ} (h : i = j) (x : S ⊗[R] grade R V i) :
    S ⊗[R] grade R V j := cast (congrArg (fun d => S ⊗[R] grade R V d) h) x

theorem gradeIncl_reindex {i j : ℕ} (h : i = j) (x : S ⊗[R] grade R V i) :
    gradeIncl R S V j (reindex R S V h x) = gradeIncl R S V i x := by
  cases h
  rfl

theorem tensorGradeMul_assoc {i j k : ℕ}
    (x : S ⊗[R] grade R V i) (y : S ⊗[R] grade R V j) (z : S ⊗[R] grade R V k) :
    reindex R S V (Nat.add_assoc i j k) (tensorGradeMul R S V (tensorGradeMul R S V x y) z) =
      tensorGradeMul R S V x (tensorGradeMul R S V y z) := by
  apply gradeIncl_injective
  rw [gradeIncl_reindex,tensorGradeMul_read,tensorGradeMul_read,tensorGradeMul_read,
    tensorGradeMul_read,mul_assoc]

def tensorUnit : S ⊗[R] grade R V 0 := 1 ⊗ₜ[R] GLCExteriorComplex.scalarGradeMap (V:=V) 1

theorem tensorUnit_read : gradeIncl R S V 0 (tensorUnit R S V) = 1 := by
  rw [tensorUnit,gradeIncl_tmul]
  change (1:S) ⊗ₜ[R] (algebraMap R (Old R V) 1) = _
  rw [map_one]
  rfl

theorem tensorGradeMul_left_unit {i : ℕ} (x : S ⊗[R] grade R V i) :
    reindex R S V (Nat.zero_add i) (tensorGradeMul R S V (tensorUnit R S V) x) = x := by
  apply gradeIncl_injective
  rw [gradeIncl_reindex,tensorGradeMul_read,tensorUnit_read,one_mul]

theorem tensorGradeMul_right_unit {i : ℕ} (x : S ⊗[R] grade R V i) :
    reindex R S V (Nat.add_zero i) (tensorGradeMul R S V x (tensorUnit R S V)) = x := by
  apply gradeIncl_injective
  rw [gradeIncl_reindex,tensorGradeMul_read,tensorUnit_read,mul_one]

def degreeOne (v : V) : grade R V 1 :=
  ⟨ι R v, by rw [exteriorPower,pow_one]; exact LinearMap.mem_range_self _ _⟩

theorem tensorGradeMul_anticomm (v w : V) (s t : S) :
    tensorGradeMul R S V (s ⊗ₜ[R] degreeOne R V v) (t ⊗ₜ[R] degreeOne R V w) +
    tensorGradeMul R S V (t ⊗ₜ[R] degreeOne R V w) (s ⊗ₜ[R] degreeOne R V v) = 0 := by
  apply gradeIncl_injective R S V 2
  rw [map_add,map_zero,tensorGradeMul_read R S V (i:=1) (j:=1),
    tensorGradeMul_read R S V (i:=1) (j:=1),gradeIncl_tmul,
    gradeIncl_tmul,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    mul_comm t s, ← TensorProduct.tmul_add]
  change (s*t) ⊗ₜ[R] (ι R v * ι R w + ι R w * ι R v) = 0
  rw [ι_add_mul_swap,TensorProduct.tmul_zero]

theorem tensorGradeMul_square (v : V) (s : S) :
    tensorGradeMul R S V (s ⊗ₜ[R] degreeOne R V v) (s ⊗ₜ[R] degreeOne R V v) = 0 := by
  apply gradeIncl_injective R S V 2
  rw [map_zero,tensorGradeMul_read R S V (i:=1) (j:=1),gradeIncl_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  change (s*s) ⊗ₜ[R] (ι R v * ι R v) = 0
  rw [ι_sq_zero,TensorProduct.tmul_zero]

end Graded

section Coordinate

open GLCExteriorSplit CategoryTheory
variable (n : ℕ)

def coordinateBaseChange (i : ℕ) :
    S ⊗[R] grade R (Fin n → R) i ≃ₗ[S] grade S (Fin n → S) i :=
  gradeBaseChange R S (Fin n → R) i ≪≫ₗ
    gradeMapEquiv (TensorProduct.piScalarRight R S S (Fin n)) i

theorem coordinate_vector (s : S) (j : Fin n) :
    TensorProduct.piScalarRight R S S (Fin n) (s ⊗ₜ[R] Pi.single j 1) =
      Pi.single j s := by
  exact (TensorProduct.piScalarRight_symm_single R S S (Fin n) s j) ▸
    (TensorProduct.piScalarRight R S S (Fin n)).apply_symm_apply (Pi.single j s)

/-- The native R-module on the tensor agrees with restriction of its
natural S-module structure. This is a genuine module isomorphism. -/
def restrictTensorIso (i : ℕ) :
    ModuleCat.of R (S ⊗[R] grade R (Fin n → R) i) ≅
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (S ⊗[R] grade R (Fin n → R) i)) := by
  let e : (S ⊗[R] grade R (Fin n → R) i) ≃ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (S ⊗[R] grade R (Fin n → R) i)) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change r • x = (algebraMap R S r) • x
        exact (IsScalarTower.algebraMap_smul S r x).symm }
  exact e.toModuleIso

def coordinateBaseChangeModule (i : ℕ) :
    ModuleCat.of R (S ⊗[R] grade R (Fin n → R) i) ≅
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S (grade S (Fin n → S) i)) :=
  restrictTensorIso R S n i ≪≫ (ModuleCat.restrictScalars (algebraMap R S)).mapIso
    (coordinateBaseChange R S n i).toModuleIso

end Coordinate

section Torus

open CategoryTheory GLCKoszulExterior GLCKoszulIteration GLCTorusConormal GLCExteriorReduction
open GLCExteriorSplit
variable (k : Type u) [Field k] (n : ℕ)

abbrev Residue := A k n ⧸ ideal k n

/-- The actual Mathlib Tor modules of the Laurent augmentation are the
exterior powers over the actual residue ring, restricted to the Laurent ring.
The algebra equivalence above transports the wedge multiplication; no
claim about Mathlib's canonical derived multiplication is made here. -/
def torusTorResidueExterior (i : ℕ) :
    ((Tor (ModuleCat.{u} (A k n)) i).obj (torusResidue k n)).obj (torusResidue k n) ≅
      (ModuleCat.restrictScalars (algebraMap (A k n) (Residue k n))).obj
        (ModuleCat.of (Residue k n) (grade (Residue k n) (Fin n → Residue k n) i)) :=
  torusTorExterior k n i ≪≫ coordinateBaseChangeModule (A k n) (Residue k n) n i

end Torus
end
end GLCExteriorBaseChange
