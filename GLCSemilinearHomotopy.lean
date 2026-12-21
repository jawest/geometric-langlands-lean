import GLCProjectiveHomotopy
import GLCExteriorSubstitution

/-! Extension of scalars preserves projective source terms. The
target stays an actual resolution over its own ring; nonflat scalar
extension is allowed, because the source need not be exact. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped TensorProduct
namespace GLCSemilinearHomotopy
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

local instance restrictEpi : (ModuleCat.restrictScalars.{u} f).PreservesEpimorphisms where
  preserves g hg := by
    rw [ModuleCat.epi_iff_surjective] at hg ⊢
    exact hg

theorem extend_projective (X : ModuleCat.{u} R) (hX : Projective X) :
    Projective ((ModuleCat.extendScalars f).obj X) :=
  (ModuleCat.extendRestrictScalarsAdj f).map_projective X hX

abbrev extended (P : ChainComplex (ModuleCat.{u} R) ℕ) :=
  ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.down ℕ)).obj P

abbrev restricted (Q : ChainComplex (ModuleCat.{u} S) ℕ) :=
  ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q

variable {P : ChainComplex (ModuleCat.{u} R) ℕ} {Q : ChainComplex (ModuleCat.{u} S) ℕ}

/-- Transpose an actual semilinear chain map to an S-linear chain map. -/
def transpose (a : P ⟶ restricted f Q) : extended f P ⟶ Q where
  f i := ((ModuleCat.extendRestrictScalarsAdj f).homEquiv (P.X i) (Q.X i)).symm (a.f i)
  comm' i j hij := by
    change ((ModuleCat.extendRestrictScalarsAdj f).homEquiv (P.X i) (Q.X i)).symm (a.f i) ≫ Q.d i j =
      (ModuleCat.extendScalars f).map (P.d i j) ≫
        ((ModuleCat.extendRestrictScalarsAdj f).homEquiv (P.X j) (Q.X j)).symm (a.f j)
    rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_left_symm]
    congr 1
    exact a.comm' i j hij

/-- Extended source terms are projective even for nonflat f. -/
theorem extended_projective [∀ i, Projective (P.X i)] (i : ℕ) : Projective ((extended f P).X i) :=
  extend_projective f (P.X i) inferInstance

/-- The original map is the adjoint of the transposed component. -/
theorem transpose_read (a : P ⟶ restricted f Q) (i : ℕ) :
    (ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _ ((transpose f a).f i) = a.f i :=
  Equiv.apply_symm_apply _ _

variable {Z : ModuleCat.{u} S} (Qres : ProjectiveResolution Z)
variable (a b : P ⟶ restricted f Qres.complex)
variable (h : a.f 0 ≫ (ModuleCat.restrictScalars f).map (Qres.π.f 0) =
              b.f 0 ≫ (ModuleCat.restrictScalars f).map (Qres.π.f 0))

/-- Two degree-zero augmentation-compatible semilinear lifts are homotopic
over S after extending the source. -/
def compareExtended [∀ i, Projective (P.X i)] :
    Homotopy (transpose f a) (transpose f b) := by
  letI : ∀ i, Projective ((extended f P).X i) := extended_projective f
  apply GLCProjectiveHomotopy.compare
  change ((ModuleCat.extendRestrictScalarsAdj f).homEquiv (P.X 0) (Qres.complex.X 0)).symm
      (a.f 0) ≫ Qres.π.f 0 =
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv (P.X 0) (Qres.complex.X 0)).symm
      (b.f 0) ≫ Qres.π.f 0
  rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm, h]

/-- The unit of extension/restriction as an actual chain map. -/
def unitChain : P ⟶ restricted f (extended f P) where
  f i := (ModuleCat.extendRestrictScalarsAdj f).unit.app (P.X i)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj f).unit.naturality (P.d i j)).symm

theorem unit_transpose (a' : P ⟶ restricted f Q) :
    unitChain (P:=P) f ≫ ((ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (transpose f a') = a' := by
  ext i : 1
  change (ModuleCat.extendRestrictScalarsAdj f).unit.app _ ≫
      (ModuleCat.restrictScalars f).map ((transpose f a').f i) = _
  exact ((ModuleCat.extendRestrictScalarsAdj f).homEquiv_unit (P.X i) (Q.X i) ((transpose f a').f i)).symm.trans (transpose_read f a' i)

/-- Restrict the compared homotopy and precompose by the unit. The target
need not be projective when restricted. -/
def compareRestricted [∀ i, Projective (P.X i)] : Homotopy a b := by
  let H := (ModuleCat.restrictScalars f).mapHomotopy (compareExtended f Qres a b h)
  exact (Homotopy.ofEq (unit_transpose f a).symm).trans
    ((H.compLeft (unitChain f)).trans (Homotopy.ofEq (unit_transpose f b)))

end
end GLCSemilinearHomotopy

namespace GLCSemilinearHomotopy
open CategoryTheory
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
variable {P : ChainComplex (ModuleCat.{u} R) ℕ} {Q : ChainComplex (ModuleCat.{u} S) ℕ}
variable (I : Ideal R) (J : Ideal S) (hIJ : I ≤ J.comap f)

/-- Reduction of a component of a semilinear chain map by the two
possibly different ideals. -/
def reduceComponent {X : ModuleCat.{u} R} {Y : ModuleCat.{u} S}
    (a : X ⟶ (ModuleCat.restrictScalars f).obj Y) :
    (R ⧸ I) ⊗[R] X →ₛₗ[f] (S ⧸ J) ⊗[S] Y :=
  GLCIdealChange.reduce f I J hIJ ((ModuleCat.semilinearMapAddEquiv f X Y).symm a)

theorem reduceComponent_one {X : ModuleCat.{u} R} {Y : ModuleCat.{u} S}
    (a : X ⟶ (ModuleCat.restrictScalars f).obj Y) (x : X) :
    reduceComponent f I J hIJ a (1 ⊗ₜ[R] x) = (1 : S ⧸ J) ⊗ₜ[S] (a x : Y) :=
  GLCIdealChange.reduce_one _ _ _ _ _ _

/-- A homotopy becomes strict equality after the two reductions
if both reduced differentials are zero. No comparison of tensor towers
or equality of extended ideals is required. -/
theorem reduced_eq_of_homotopy {a b : P ⟶ restricted f Q} (H : Homotopy a b)
    (hp : ∀ i j (x : P.X i), (1 : R ⧸ I) ⊗ₜ[R] P.d i j x = 0)
    (hq : ∀ i j (y : Q.X i), (1 : S ⧸ J) ⊗ₜ[S] Q.d i j y = 0)
    (i : ℕ) :
    reduceComponent f I J hIJ (a.f i) = reduceComponent f I J hIJ (b.f i) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := GLCIdealChange.tensor_one_surjective I z
  rw [reduceComponent_one,reduceComponent_one]
  let c := ComplexShape.down ℕ
  let A : Q.X i := a.f i x
  let B : Q.X i := b.f i x
  let U : Q.X i := H.hom (c.next i) i (P.d i (c.next i) x)
  let V : Q.X i := Q.d (c.prev i) i (H.hom i (c.prev i) x)
  have e := congrArg (fun q : P.X i ⟶ (restricted f Q).X i => q x) (H.comm i)
  change A = U + V + B at e
  have ee := congrArg (fun y : Q.X i => (1 : S ⧸ J) ⊗ₜ[S] y) e
  change (1 : S ⧸ J) ⊗ₜ[S] A = (1 : S ⧸ J) ⊗ₜ[S] (U + V + B) at ee
  rw [TensorProduct.tmul_add,TensorProduct.tmul_add] at ee
  have hv : (1 : S ⧸ J) ⊗ₜ[S] V = 0 := hq _ _ _
  have hx := reduceComponent_one f I J hIJ (H.hom (c.next i) i) (P.d i (c.next i) x)
  change _ = (1 : S ⧸ J) ⊗ₜ[S] U at hx
  rw [hp,map_zero] at hx
  rw [← hx,hv,zero_add,zero_add] at ee
  exact ee

end
end GLCSemilinearHomotopy

namespace GLCSemilinearHomotopy
open CategoryTheory CategoryTheory.Limits GLCKoszulExterior GLCExteriorSplit
open GLCExteriorComplex GLCExteriorAugmentation
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
variable {P : ChainComplex (ModuleCat.{u} R) ℕ} {Z : ModuleCat.{u} S}
variable (Qres : ProjectiveResolution Z)
variable (a b : P ⟶ restricted f Qres.complex)
variable (I : Ideal R) (J : Ideal S) (hIJ : I ≤ J.comap f)

/-- Any two augmentation-compatible semilinear lifts agree after reduction
when both reduced differentials vanish. No flatness or equality of extended
ideals is required. -/
theorem reduced_eq_of_aug [∀ i, Projective (P.X i)]
    (h : a.f 0 ≫ (ModuleCat.restrictScalars f).map (Qres.π.f 0) =
         b.f 0 ≫ (ModuleCat.restrictScalars f).map (Qres.π.f 0))
    (hp : ∀ i j (x : P.X i), (1 : R ⧸ I) ⊗ₜ[R] P.d i j x = 0)
    (hq : ∀ i j (y : Qres.complex.X i), (1 : S ⧸ J) ⊗ₜ[S] Qres.complex.d i j y = 0)
    (i : ℕ) :
    reduceComponent f I J hIJ (a.f i) = reduceComponent f I J hIJ (b.f i) :=
  reduced_eq_of_homotopy f I J hIJ (compareRestricted f Qres a b h) hp hq i

section Exterior

variable {V : Type u} [AddCommGroup V] [Module R V]
variable (l : Module.Dual R V) (K : Ideal R)

/-- Exterior differentials vanish on reduction whenever the values of
the contraction functional lie in the coefficient ideal. -/
theorem exterior_reduction_zero (hl : ∀ v, l v ∈ K) (i j : ℕ)
    (x : (complex l).X i) : (1 : R ⧸ K) ⊗ₜ[R] (complex l).d i j x = 0 := by
  by_cases e : i = j+1
  · subst i
    rw [differential]
    change (1 : R ⧸ K) ⊗ₜ[R] diff l j x = 0
    apply GLCExteriorReduction.diff_tmul_zero (ModuleCat.of R (R ⧸ K)) l _ j x 1
    intro v r
    change Ideal.Quotient.mk K (l v) * r = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (hl v),zero_mul]
  · have ne : ¬ (ComplexShape.down ℕ).Rel i j := by
      simpa [ComplexShape.down_Rel,eq_comm] using e
    rw [(complex l).shape _ _ ne]
    change (1 : R ⧸ K) ⊗ₜ[R] (0 : (complex l).X j) = 0
    exact TensorProduct.tmul_zero _ _

end Exterior

section Regular
open RingTheory.Sequence GLCExteriorSubstitution

variable [Algebra R S] {n m : ℕ}
variable (l : Module.Dual R (Fin n → R)) (l' : Module.Dual S (Fin m → S))
variable (I' : Ideal R) (J' : Ideal S) (h' : I' ≤ J'.comap (algebraMap R S))
variable (hs : (I' : Submodule R R) = LinearMap.range l)
variable (ht : (J' : Submodule S S) = LinearMap.range l')
variable (hr : IsWeaklyRegular R (values l)) (hr' : IsWeaklyRegular S (values l'))
variable (g g' : (Fin n → R) →ₛₗ[algebraMap R S] (Fin m → S))
variable (hg : ∀ v, l' (g v) = algebraMap R S (l v))
variable (hg' : ∀ v, l' (g' v) = algebraMap R S (l v))

include I' h' in
theorem exterior_aug_eq :
    (chainMap g l l' hg).f 0 ≫ (ModuleCat.restrictScalars (algebraMap R S)).map
      ((canonicalResolutionOfIdeal l' J' ht hr').π.f 0) =
    (chainMap g' l l' hg').f 0 ≫ (ModuleCat.restrictScalars (algebraMap R S)).map
      ((canonicalResolutionOfIdeal l' J' ht hr').π.f 0) := by
  have hq : (canonicalResolutionOfIdeal l' J' ht hr').π.f 0 =
      ModuleCat.ofHom (degreeZeroAug (V:=Fin m → S) J') :=
    chainAug_zero J' l' (mem_of_range l' J' ht)
  rw [hq]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change degreeZeroAug J' (gradeMapSemi g 0 x) =
      degreeZeroAug J' (gradeMapSemi g' 0 x)
  rw [degreeZeroAug_comm g I' J' h',degreeZeroAug_comm g' I' J' h']

include l l' hs ht hr hr' hg hg' in
/-- Independence of the reduced maps in every degree, not merely degree one. -/
theorem exterior_reduced_eq (i : ℕ) :
    reducedGrade g I' J' h' i = reducedGrade g' I' J' h' i := by
  let P := canonicalResolutionOfIdeal l I' hs hr
  let Q := canonicalResolutionOfIdeal l' J' ht hr'
  letI : ∀ i, Projective ((complex l).X i) := P.projective
  have e := reduced_eq_of_aug (algebraMap R S) Q
    (chainMap g l l' hg) (chainMap g' l l' hg') I' J' h'
    (exterior_aug_eq l l' I' J' h' ht hr' g g' hg hg')
    (exterior_reduction_zero l I' (mem_of_range l I' hs))
    (exterior_reduction_zero l' J' (mem_of_range l' J' ht)) i
  exact e

end Regular
end
end GLCSemilinearHomotopy

namespace GLCSemilinearHomotopy.Torus
open CategoryTheory RingTheory.Sequence GLCKoszulExterior GLCExteriorSplit
open GLCExteriorComplex GLCExteriorAugmentation GLCExteriorSubstitution
open GLCTorusConormal GLCExteriorBaseChange
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable (k : Type u) [Field k] {n m : ℕ} (L : GLCTorusFrame.W n →+ GLCTorusFrame.W m)
variable (g : Vectors k n →ₛₗ[((pull k n L).toRingHom)] Vectors k m)

def torMapFor (i : ℕ) : T k n i →ₛₗ[((pull k n L).toRingHom)] T k m i := by
  letI : Algebra (A k n) (A k m) := ((pull k n L).toRingHom).toAlgebra
  exact (torusCanonicalTensor k m i).inv.hom.comp
    ((reducedGrade g (ideal k n) (ideal k m) (ideal_pull k n L) i).comp
      (torusCanonicalTensor k n i).hom.hom)

/-- The published actual Tor map is independent of the chosen functional-compatible
semilinear exterior lift in every degree and rank, including nonflat maps. -/
theorem torMapFor_eq (hg : ∀ v,
    scalarFunctional k m (g v) = ((pull k n L).toRingHom) (scalarFunctional k n v))
    (i : ℕ) : torMapFor k L g i = GLCExteriorSubstitution.Torus.actualTorMap k L i := by
  letI : Algebra (A k n) (A k m) := ((pull k n L).toRingHom).toAlgebra
  have e := exterior_reduced_eq (scalarFunctional k n) (scalarFunctional k m)
    (ideal k n) (ideal k m) (ideal_pull k n L)
    (torusIdeal_range k n) (torusIdeal_range k m)
    (torus_values_regular k n) (torus_values_regular k m)
    g (GLCExteriorSubstitution.Torus.lift k L) hg
    (GLCExteriorSubstitution.Torus.lift_functional k L) i
  change (torusCanonicalTensor k m i).inv.hom.comp
    ((reducedGrade g (ideal k n) (ideal k m) (ideal_pull k n L) i).comp
      (torusCanonicalTensor k n i).hom.hom) =
    (torusCanonicalTensor k m i).inv.hom.comp
      ((reducedGrade (GLCExteriorSubstitution.Torus.lift k L) (ideal k n) (ideal k m)
        (ideal_pull k n L) i).comp (torusCanonicalTensor k n i).hom.hom)
  rw [e]

end
end GLCSemilinearHomotopy.Torus

namespace GLCSemilinearHomotopy.Regression
open CategoryTheory GLCKoszulExterior GLCExteriorSplit GLCExteriorComplex
open GLCExteriorAugmentation GLCTorusConormal GLCTorusRegularCoordinates
open GLCExteriorSubstitution
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable (k : Type u) [Field k]

/-- A genuinely nonzero degree-one syzygy in rank two. -/
def syzygy : Vectors k 2 :=
  coord k 2 1 • axisVector k 2 0 - coord k 2 0 • axisVector k 2 1

theorem syzygy_cycle : scalarFunctional k 2 (syzygy k) = 0 := by
  rw [syzygy,map_sub,map_smul,map_smul,scalarFunctional_axis,scalarFunctional_axis,
    smul_eq_mul,smul_eq_mul,mul_comm (coord k 2 1),sub_self]

theorem syzygy_nonzero : syzygy k ≠ 0 := by
  intro hz
  have e := congrFun hz 1
  change coord k 2 1 * (Pi.single 0 (1 : A k 2) : Fin 2 → A k 2) 1 -
    coord k 2 0 * (Pi.single 1 (1 : A k 2) : Fin 2 → A k 2) 1 = 0 at e
  simp [Pi.single_apply] at e
  exact coord_ne_zero k 2 0 e

def plain : Vectors k 2 →ₛₗ[algebraMap (A k 2) (A k 2)] Vectors k 2 :=
  columnMap (axisVector k 2)

def alteredColumns (j : Fin 2) : Vectors k 2 :=
  axisVector k 2 j + if j = 0 then syzygy k else 0

def altered : Vectors k 2 →ₛₗ[algebraMap (A k 2) (A k 2)] Vectors k 2 :=
  columnMap (alteredColumns k)

theorem plain_functional (v : Vectors k 2) :
    scalarFunctional k 2 (plain k v) = algebraMap (A k 2) (A k 2) (scalarFunctional k 2 v) :=
  columnMap_functional _ _ _ (fun _ => by rfl) v

theorem altered_functional (v : Vectors k 2) :
    scalarFunctional k 2 (altered k v) = algebraMap (A k 2) (A k 2) (scalarFunctional k 2 v) := by
  apply columnMap_functional
  intro j
  rw [alteredColumns,map_add]
  split
  · rw [syzygy_cycle,add_zero]; rfl
  · rw [map_zero,add_zero]; rfl

/-- A literal difference of the underlying lifts before reduction. -/
theorem distinct : plain k ≠ altered k := by
  intro h
  have e := DFunLike.congr_fun h (axisVector k 2 0)
  change columnMap (axisVector k 2) (Pi.single 0 1) =
    columnMap (alteredColumns k) (Pi.single 0 1) at e
  rw [columnMap_basis,columnMap_basis,alteredColumns,if_pos rfl] at e
  exact syzygy_nonzero k ((add_left_cancel (show axisVector k 2 0 + syzygy k =
    axisVector k 2 0 + 0 from e.symm.trans (add_zero _).symm)))

theorem self_ideal : ideal k 2 ≤ (ideal k 2).comap (algebraMap (A k 2) (A k 2)) :=
  fun _ h => h

/-- The actual degree-one exterior maps also differ before reduction. -/
theorem distinct_gradeOne :
    gradeMapSemi (plain k) 1 ≠ gradeMapSemi (altered k) 1 := by
  let A₀ := A k 2
  let p : Module.Dual A₀ (Vectors k 2) := LinearMap.proj 1
  let v := axisVector k 2 0
  intro h
  have e := DFunLike.congr_fun h (GLCExteriorBaseChange.degreeOne A₀ (Vectors k 2) v)
  have ea : gradeMapSemi (plain k) 1 (GLCExteriorBaseChange.degreeOne A₀ (Vectors k 2) v) =
      GLCExteriorBaseChange.degreeOne A₀ (Vectors k 2) (plain k v) := by
    apply Subtype.ext
    exact exteriorMap_ι _ _
  have eb : gradeMapSemi (altered k) 1 (GLCExteriorBaseChange.degreeOne A₀ (Vectors k 2) v) =
      GLCExteriorBaseChange.degreeOne A₀ (Vectors k 2) (altered k v) := by
    apply Subtype.ext
    exact exteriorMap_ι _ _
  rw [ea,eb] at e
  have q := congrArg (fun z : grade A₀ (Vectors k 2) 1 => scalarRead (diff p 0 z)) e
  dsimp only at q
  rw [scalarRead_diff_ι,scalarRead_diff_ι] at q
  change p (columnMap (axisVector k 2) (Pi.single 0 1)) =
    p (columnMap (alteredColumns k) (Pi.single 0 1)) at q
  rw [columnMap_basis,columnMap_basis,alteredColumns,if_pos rfl,map_add,syzygy,map_sub,map_smul,map_smul] at q
  change (Pi.single 0 (1 : A₀) : Fin 2 → A₀) 1 =
    (Pi.single 0 (1 : A₀) : Fin 2 → A₀) 1 +
      (coord k 2 1 * (Pi.single 0 (1 : A₀) : Fin 2 → A₀) 1 -
        coord k 2 0 * (Pi.single 1 (1 : A₀) : Fin 2 → A₀) 1) at q
  simp [Pi.single_apply] at q
  exact coord_ne_zero k 2 0 (by simpa [eq_comm] using q)

/-- Despite the nonzero chain-level difference, the reduced maps agree
in every degree. -/
theorem same_reduced (i : ℕ) :
    reducedGrade (plain k) (ideal k 2) (ideal k 2) (self_ideal k) i =
      reducedGrade (altered k) (ideal k 2) (ideal k 2) (self_ideal k) i :=
  exterior_reduced_eq _ _ _ _ (self_ideal k)
    (torusIdeal_range k 2) (torusIdeal_range k 2) (torus_values_regular k 2) (torus_values_regular k 2)
    _ _ (plain_functional k) (altered_functional k) i

end
end GLCSemilinearHomotopy.Regression
