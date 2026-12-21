import GLCExteriorAugmentation
import GLCIdealChange

/-! Semilinear naturality of the exterior Koszul chain model under an
arbitrary ring map. The lifts of coordinate values are not assumed invertible,
nor is the scalar extension assumed flat. -/
open CategoryTheory CategoryTheory.Limits ExteriorAlgebra
open GLCKoszulExterior GLCExteriorSplit GLCExteriorComplex
open scoped TensorProduct
namespace GLCExteriorSubstitution
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R S V W : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]

local instance targetAlgebra : Algebra R (E S W) := Algebra.compHom _ (algebraMap R S)
local instance targetTower : IsScalarTower R S (E S W) := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (g : V →ₛₗ[(algebraMap R S)] W)

def generators : V →ₗ[R] E S W where
  toFun v := ι S (g v)
  map_add' v w := by rw [map_add,map_add]
  map_smul' r v := by
    change ι S (g (r • v)) = r • ι S (g v)
    rw [g.map_smulₛₗ,map_smul, ← IsScalarTower.algebraMap_smul S r]

def exteriorMap : E R V →ₐ[R] E S W :=
  ExteriorAlgebra.lift R ⟨generators g, fun v => ι_sq_zero (g v)⟩

theorem exteriorMap_ι (v : V) : exteriorMap g (ι R v) = ι S (g v) :=
  ExteriorAlgebra.lift_ι_apply R (generators g) _ v

theorem exteriorMap_scalar (r : R) :
    exteriorMap g (algebraMap R (E R V) r) = algebraMap S (E S W) ((algebraMap R S) r) :=
  (exteriorMap g).commutes r

theorem exteriorMap_smul (r : R) (x : E R V) :
    exteriorMap g (r • x) = (algebraMap R S) r • exteriorMap g x := by
  rw [map_smul, ← IsScalarTower.algebraMap_smul S r]

/-- The semilinear map preserves the genuine homogeneous exterior powers. -/
theorem exteriorMap_grade {i : ℕ} {x : E R V} (hx : x ∈ ⋀[R]^i V) :
    exteriorMap g x ∈ ⋀[S]^i W := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [exteriorMap_scalar, exteriorPower, pow_zero]
    exact ⟨(algebraMap R S) r, (Algebra.algebraMap_eq_smul_one (R:=S) ((algebraMap R S) r)).symm⟩
  | add x y p hx hy ix iy =>
    rw [map_add]
    exact Submodule.add_mem _ ix iy
  | mem_mul m hm p x hx ih =>
    obtain ⟨v,rfl⟩ := hm
    rw [map_mul,exteriorMap_ι]
    exact wedge_grade (g v) ih

variable (l : Module.Dual R V) (l' : Module.Dual S W)
variable (h : ∀ v, l' (g v) = (algebraMap R S) (l v))

include h in
/-- Contraction commutes with a semilinear exterior map when the
degree-one functional square commutes. The signed insertion rule
checks every word, not merely the first two degrees. -/
theorem exteriorMap_D (x : E R V) :
    D l' (exteriorMap g x) = exteriorMap g (D l x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [exteriorMap_scalar,D_scalar,D_scalar,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | ι_mul v x hx =>
    rw [map_mul,exteriorMap_ι,D_insert,D_insert,map_sub,exteriorMap_smul,map_mul,
      exteriorMap_ι,hx,h]

/-- An actual map on each homogeneous term. -/
def gradeMapSemi (i : ℕ) : grade R V i →ₛₗ[(algebraMap R S)] grade S W i where
  toFun x := ⟨exteriorMap g x, exteriorMap_grade g x.property⟩
  map_add' x y := Subtype.ext (map_add (exteriorMap g) (x : E R V) y)
  map_smul' r x := Subtype.ext (exteriorMap_smul g r x)

theorem gradeMapSemi_apply (i : ℕ) (x : grade R V i) :
    (gradeMapSemi g i x : E S W) = exteriorMap g x := rfl

include h in
theorem gradeMapSemi_diff (i : ℕ) (x : grade R V (i+1)) :
    diff l' i (gradeMapSemi g (i+1) x) = gradeMapSemi g i (diff l i x) :=
  Subtype.ext (exteriorMap_D g l l' h x)

/-- A chain map to the restriction of scalars of the target complex. -/
def chainMap : complex l ⟶ ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (complex l') where
  f i := ModuleCat.semilinearMapAddEquiv (algebraMap R S) _ _ (gradeMapSemi g i)
  comm' i j hij := by
    have e : i = j+1 := by change j+1 = i at hij; exact hij.symm
    subst i
    rw [differential]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((complex l').d (j+1) j) (gradeMapSemi g (j+1) x) =
        gradeMapSemi g j (diff l j x)
    rw [differential]
    exact gradeMapSemi_diff g l l' h j x

section Augmentation
open GLCExteriorAugmentation
variable (I : Ideal R) (J : Ideal S) (hi : I ≤ J.comap (algebraMap R S))

def quotientMap : R ⧸ I →+* S ⧸ J :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (algebraMap R S))
    (fun _ hr => (Ideal.Quotient.eq_zero_iff_mem).mpr (hi hr))

theorem quotientMap_mk (r : R) :
    quotientMap I J hi (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J (algebraMap R S r) := rfl

/-- The genuine exterior augmentation square is preserved. -/
theorem augmentation_comm (x : E R V) :
    augmentation J (exteriorMap g x) = quotientMap I J hi (augmentation I x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [exteriorMap_scalar,augmentation_scalar,augmentation_scalar,quotientMap_mk]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
  | ι_mul v x hx => rw [map_mul, exteriorMap_ι, map_mul, augmentation_generator, zero_mul,
      map_mul, augmentation_generator, zero_mul, map_zero]

/-- The degree-zero augmentation of the actual exterior complex
has the same square. -/
theorem degreeZeroAug_comm (x : grade R V 0) :
    degreeZeroAug J (gradeMapSemi g 0 x) = quotientMap I J hi (degreeZeroAug I x) :=
  augmentation_comm g I J hi x

end Augmentation

section Columns
open GLCExteriorAugmentation
variable {n m : ℕ}
variable (a : Module.Dual R (Fin n → R)) (b : Module.Dual S (Fin m → S))
variable (I : Ideal R) (J : Ideal S) (hi : I ≤ J.comap (algebraMap R S))
variable (ha : (I : Submodule R R) = LinearMap.range a)
variable (hb : (J : Submodule S S) = LinearMap.range b)

include hi ha hb in
theorem columns_exist : ∀ j : Fin n, ∃ y : Fin m → S,
    b y = algebraMap R S (a (Pi.single j 1)) := by
  intro j
  have hx : a (Pi.single j 1) ∈ I := by rw [ha]; exact LinearMap.mem_range_self _ _
  have hy : algebraMap R S (a (Pi.single j 1)) ∈ J := hi hx
  rw [hb] at hy
  exact hy

def columns : Fin n → Fin m → S :=
  fun j => Classical.choose (columns_exist a b I J hi ha hb j)

theorem columns_spec (j : Fin n) :
    b (columns a b I J hi ha hb j) = algebraMap R S (a (Pi.single j 1)) :=
  Classical.choose_spec (columns_exist a b I J hi ha hb j)

/-- Semilinear map given by arbitrary columns, including rectangular matrices. -/
def columnMap (c : Fin n → Fin m → S) : (Fin n → R) →ₛₗ[algebraMap R S] (Fin m → S) where
  toFun v := ∑ j : Fin n, algebraMap R S (v j) • c j
  map_add' x y := by
    simp only [Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' r v := by
    change ∑ j : Fin n, algebraMap R S (r * v j) • c j =
      algebraMap R S r • ∑ j : Fin n, algebraMap R S (v j) • c j
    simp only [map_mul,mul_smul,Finset.smul_sum]

theorem columnMap_basis (c : Fin n → Fin m → S) (j : Fin n) :
    columnMap (R:=R) c (Pi.single j 1) = c j := by
  classical
  change (∑ i : Fin n, algebraMap R S ((Pi.single j (1:R) : Fin n → R) i) • c i) = _
  simp [Pi.single_apply]

theorem columnMap_functional (c : Fin n → Fin m → S)
    (hc : ∀ j, b (c j) = algebraMap R S (a (Pi.single j 1))) (x : Fin n → R) :
    b (columnMap c x) = algebraMap R S (a x) := by
  change b (∑ j : Fin n, algebraMap R S (x j) • c j) = _
  rw [map_sum]
  conv_rhs => rw [coordinate_expansion x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,hc,map_smul,smul_eq_mul,smul_eq_mul,map_mul]

def chosenColumnMap : (Fin n → R) →ₛₗ[algebraMap R S] (Fin m → S) :=
  columnMap (columns a b I J hi ha hb)

theorem chosenColumnMap_functional (v : Fin n → R) :
    b (chosenColumnMap a b I J hi ha hb v) = algebraMap R S (a v) :=
  columnMap_functional a b _ (columns_spec a b I J hi ha hb) v

end Columns
end
end GLCExteriorSubstitution

namespace GLCExteriorSubstitution
open CategoryTheory CategoryTheory.MonoidalCategory
open GLCKoszulExterior GLCExteriorSplit GLCExteriorComplex GLCExteriorAugmentation
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R S V W : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
variable (g : V →ₛₗ[algebraMap R S] W)
variable (l : Module.Dual R V) (l' : Module.Dual S W)
variable (h : ∀ v, l' (g v) = algebraMap R S (l v))
variable (I : Ideal R) (J : Ideal S) (hi : I ≤ J.comap (algebraMap R S))

/-- Reduction on each degree uses the actual tensor quotient construction. -/
def reducedGrade (i : ℕ) :
    (R ⧸ I) ⊗[R] grade R V i →ₛₗ[algebraMap R S] (S ⧸ J) ⊗[S] grade S W i :=
  GLCIdealChange.reduce (algebraMap R S) I J hi (gradeMapSemi g i)

theorem reducedGrade_one (i : ℕ) (x : grade R V i) :
    reducedGrade g I J hi i (1 ⊗ₜ[R] x) = 1 ⊗ₜ[S] gradeMapSemi g i x :=
  GLCIdealChange.reduce_one _ I J hi _ x

abbrev residueComplex (I : Ideal R) (l : Module.Dual R V) :=
  ((GLCExteriorReduction.F (ModuleCat.of R (R ⧸ I))).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (complex l)

/-- Actual map on the tensor-reduced complexes, even before using regularity
or the vanishing of the reduced differentials. -/
def reducedChain : residueComplex I l ⟶
    ((ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (residueComplex J l') where
  f i := ModuleCat.semilinearMapAddEquiv (algebraMap R S) _ _ (reducedGrade g I J hi i)
  comm' i j hij := by
    have e : i = j+1 := by change j+1=i at hij; exact hij.symm
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := GLCIdealChange.tensor_one_surjective I z
    change ((residueComplex J l').d (j+1) j)
      (reducedGrade g I J hi (j+1) (1 ⊗ₜ[R] x)) =
      reducedGrade g I J hi j (((residueComplex I l).d (j+1) j) (1 ⊗ₜ[R] x))
    rw [reducedGrade_one]
    change ((GLCExteriorReduction.F (ModuleCat.of S (S ⧸ J))).map ((complex l').d (j+1) j))
      (1 ⊗ₜ[S] gradeMapSemi g (j+1) x) =
      reducedGrade g I J hi j
        (((GLCExteriorReduction.F (ModuleCat.of R (R ⧸ I))).map ((complex l).d (j+1) j))
          (1 ⊗ₜ[R] x))
    rw [differential,differential]
    change ((ModuleCat.of S (S ⧸ J)) ◁ ModuleCat.ofHom (diff l' j))
      (1 ⊗ₜ[S] gradeMapSemi g (j+1) x) =
      reducedGrade g I J hi j
        (((ModuleCat.of R (R ⧸ I)) ◁ ModuleCat.ofHom (diff l j)) (1 ⊗ₜ[R] x))
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply]
    change (1 : S ⧸ J) ⊗ₜ[S] diff l' j (gradeMapSemi g (j+1) x) =
      reducedGrade g I J hi j ((1 : R ⧸ I) ⊗ₜ[R] diff l j x)
    rw [reducedGrade_one,gradeMapSemi_diff g l l' h]

end
end GLCExteriorSubstitution

namespace GLCExteriorSubstitution.Torus
open CategoryTheory CategoryTheory.MonoidalCategory
open GLCKoszulExterior GLCExteriorSplit GLCExteriorComplex GLCExteriorAugmentation GLCTorusConormal GLCExteriorBaseChange
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable (k : Type u) [Field k] {n m : ℕ}
variable (L : GLCTorusFrame.W n →+ GLCTorusFrame.W m)

/-- A functional-compatible semilinear lift for any integral character
map, even with unequal ranks or a noninvertible map. -/
def lift : Vectors k n →ₛₗ[((pull k n L).toRingHom)] Vectors k m := by
  letI : Algebra (A k n) (A k m) := ((pull k n L).toRingHom).toAlgebra
  exact chosenColumnMap (scalarFunctional k n) (scalarFunctional k m)
    (ideal k n) (ideal k m) (ideal_pull k n L)
    (torusIdeal_range k n) (torusIdeal_range k m)

theorem lift_functional (v : Vectors k n) :
    scalarFunctional k m (lift k L v) = ((pull k n L).toRingHom) (scalarFunctional k n v) := by
  letI : Algebra (A k n) (A k m) := ((pull k n L).toRingHom).toAlgebra
  exact chosenColumnMap_functional _ _ _ _ (ideal_pull k n L)
    (torusIdeal_range k n) (torusIdeal_range k m) v

def gradeLift (i : ℕ) : grade (A k n) (Vectors k n) i →ₛₗ[((pull k n L).toRingHom)] grade (A k m) (Vectors k m) i := by
  letI : Algebra (A k n) (A k m) := ((pull k n L).toRingHom).toAlgebra
  exact gradeMapSemi (lift k L) i

/-- Actual exterior projective resolutions before reduction. -/
def resolutionMap : (torusCanonicalResolution k n).complex ⟶
    ((ModuleCat.restrictScalars ((pull k n L).toRingHom)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (torusCanonicalResolution k m).complex := by
  letI : Algebra (A k n) (A k m) := ((pull k n L).toRingHom).toAlgebra
  exact chainMap (lift k L) (scalarFunctional k n) (scalarFunctional k m) (lift_functional k L)

/-- Actual tensor-reduced chain map associated to the explicit chosen lift. -/
def reductionMap : residueComplex (ideal k n) (scalarFunctional k n) ⟶
    ((ModuleCat.restrictScalars ((pull k n L).toRingHom)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (residueComplex (ideal k m) (scalarFunctional k m)) := by
  letI : Algebra (A k n) (A k m) := ((pull k n L).toRingHom).toAlgebra
  exact reducedChain (lift k L) (scalarFunctional k n) (scalarFunctional k m) (lift_functional k L)
    (ideal k n) (ideal k m) (ideal_pull k n L)

/-- Actual Mathlib Tor in every degree, via the reduced complex and
its zero-differential identification. This is the map of the chosen
exterior lift, not a claim of lift independence. -/
def actualTorMap (i : ℕ) : T k n i →ₛₗ[((pull k n L).toRingHom)] T k m i :=
  (torusCanonicalTensor k m i).inv.hom.comp
    ((GLCIdealChange.reduce ((pull k n L).toRingHom) (ideal k n) (ideal k m) (ideal_pull k n L)
      (gradeLift k L i)).comp (torusCanonicalTensor k n i).hom.hom)

theorem actualTorMap_read (i : ℕ) (x : grade (A k n) (Vectors k n) i) :
    tensorRead k m i (actualTorMap k L i
      (tensorWrite k n i ((1 : Residue k n) ⊗ₜ[A k n] x))) =
      (1 : Residue k m) ⊗ₜ[A k m] gradeLift k L i x := by
  change tensorRead k m i (tensorWrite k m i
    (GLCIdealChange.reduce ((pull k n L).toRingHom) (ideal k n) (ideal k m) (ideal_pull k n L) (gradeLift k L i)
      (tensorRead k n i (tensorWrite k n i ((1 : Residue k n) ⊗ₜ[A k n] x))))) = _
  rw [read_write,read_write,GLCIdealChange.reduce_one]

/-- The Tor comparison is literally the indicated component of the
actual reduction map, read through the canonical tensor isomorphisms. -/
theorem actualTorMap_reduction (i : ℕ) (x : T k n i) :
    tensorRead k m i (actualTorMap k L i x) =
      (reductionMap k L).f i (tensorRead k n i x) := by
  change tensorRead k m i (tensorWrite k m i
    (GLCIdealChange.reduce ((pull k n L).toRingHom) (ideal k n) (ideal k m) (ideal_pull k n L)
      (gradeLift k L i) (tensorRead k n i x))) = _
  rw [read_write]
  rfl

/-- The first coordinate projection from rank two to rank one. -/
def firstProjection : GLCTorusFrame.W 2 →+ GLCTorusFrame.W 1 where
  toFun v _ := v 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem projection_functional (v : Vectors k 2) :
    scalarFunctional k 1 (lift k firstProjection v) =
      (pull k 2 firstProjection) (scalarFunctional k 2 v) :=
  lift_functional k firstProjection v

/-- For unequal ranks, the map on Tor above the target rank is zero. -/
theorem actualTorMap_high (i : ℕ) (hm : i > m) (x : T k n i) :
    actualTorMap k L i x = 0 := by
  have hz := GLCKoszulIteration.torusTor_high k m i hm
  have e := hz.eq_of_src (𝟙 (T k m i)) 0
  exact congrArg (fun q : T k m i ⟶ T k m i => q (actualTorMap k L i x)) e

end
end GLCExteriorSubstitution.Torus

namespace GLCExteriorSubstitution.Regression
open ExteriorAlgebra
open GLCKoszulExterior
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (K : Type u) [Field K]

def e (j : Fin 3) : Fin 3 → K := Pi.single j 1
def a : Fin 2 → K := Pi.single 0 1
def b : Fin 2 → K := Pi.single 1 1

/-- The three columns (2,0), (0,-1), (1,1), over any field.
This tests the reduced exterior matrix calculation separately from the
identification of chosen Laurent lifts with that matrix. -/
def cols (j : Fin 3) : Fin 2 → K :=
  if j = 0 then (2 : K) • a K else if j = 1 then -b K else a K + b K

def matrix : (Fin 3 → K) →ₛₗ[algebraMap K K] (Fin 2 → K) :=
  columnMap (cols K)

def top : E K (Fin 2 → K) := ι K (a K) * ι K (b K)

def image (i j : Fin 3) : E K (Fin 2 → K) :=
  exteriorMap (matrix K) (ι K (e K i) * ι K (e K j))

theorem matrix_basis (j : Fin 3) : matrix K (e K j) = cols K j :=
  columnMap_basis (cols K) j

theorem image01 : image K 0 1 = (-2 : K) • top K := by
  rw [image,map_mul,exteriorMap_ι,exteriorMap_ι,matrix_basis,matrix_basis]
  simp only [cols,if_true,if_pos rfl,show (1 : Fin 3) ≠ 0 by decide,if_false,map_smul,map_neg,
    mul_neg,smul_mul_assoc,neg_smul,top]

theorem image02 : image K 0 2 = (2 : K) • top K := by
  rw [image,map_mul,exteriorMap_ι,exteriorMap_ι,matrix_basis,matrix_basis]
  simp only [cols,if_true,if_pos rfl,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    if_false,map_smul,map_add,smul_mul_assoc,mul_add,ι_sq_zero,smul_zero,zero_add,top]

theorem image12 : image K 1 2 = top K := by
  rw [image,map_mul,exteriorMap_ι,exteriorMap_ι,matrix_basis,matrix_basis]
  simp only [cols,show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide,if_false,if_true,if_pos rfl,map_neg,map_add,neg_mul,mul_add,ι_sq_zero,add_zero,top]
  rw [GLCExteriorSplit.split_anticomm (b K) (a K), neg_neg,neg_zero,add_zero]

theorem top_ne_zero : top K ≠ 0 := by
  intro hz
  let p : Module.Dual K (Fin 2 → K) := LinearMap.proj 0
  let q : Module.Dual K (Fin 2 → K) := LinearMap.proj 1
  have hpa : p (a K) = 1 := by simp [p,a]
  have hpb : p (b K) = 0 := by simp [p,b,Pi.single_apply]
  have hqb : q (b K) = 1 := by simp [q,b]
  have d : D p (top K) = ι K (b K) := by
    rw [top,D_insert,hpa,one_smul,
      show D p (ι K (b K)) = algebraMap K (E K (Fin 2 → K)) (p (b K)) from
        CliffordAlgebra.contractLeft_ι _ _ _,hpb,map_zero,mul_zero,sub_zero]
  have he := congrArg (D p) hz
  rw [d,map_zero] at he
  have he' := congrArg (D q) he
  rw [show D q (ι K (b K)) = algebraMap K (E K (Fin 2 → K)) (q (b K)) from
    CliffordAlgebra.contractLeft_ι _ _ _,hqb,map_one,map_zero] at he'
  exact one_ne_zero he'

end
end GLCExteriorSubstitution.Regression
