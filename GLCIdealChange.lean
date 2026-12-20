import GLCTorusConormal
import GLCIdealMixed
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace GLCIdealChange
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {R S : Type u} [CommRing R] [CommRing S]
variable (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I ≤ J.comap f)

/-- Restriction of the ring map to the two ideals. -/
def idealMap : I →ₛₗ[f] J where
  toFun x := ⟨f x, h x.property⟩
  map_add' x y := Subtype.ext (map_add f (x : R) (y : R))
  map_smul' r x := Subtype.ext (map_mul f r (x : R))

@[simp] theorem idealMap_val (x : I) : (idealMap f I J h x : S) = f (x : R) := rfl

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

include h in
theorem reduce_le (g : M →ₛₗ[f] N) :
    I • (⊤ : Submodule R M) ≤ (J • (⊤ : Submodule S N)).comap g := by
  apply Submodule.smul_le.2
  intro r hr x hx
  change g (r • x) ∈ J • (⊤ : Submodule S N)
  rw [g.map_smulₛₗ]
  exact Submodule.smul_mem_smul (h hr) Submodule.mem_top

/-- Tensor reduction along a semilinear map; no flatness hypothesis. -/
def reduce (g : M →ₛₗ[f] N) : ((R ⧸ I) ⊗[R] M) →ₛₗ[f] ((S ⧸ J) ⊗[S] N) :=
  (TensorProduct.quotTensorEquivQuotSMul N J).symm.toLinearMap.comp
    ((Submodule.mapQ (I • (⊤ : Submodule R M)) (J • (⊤ : Submodule S N)) g
      (reduce_le f I J h g)).comp
      (TensorProduct.quotTensorEquivQuotSMul M I).toLinearMap)

@[simp] theorem reduce_one (g : M →ₛₗ[f] N) (x : M) :
    reduce f I J h g (1 ⊗ₜ[R] x) = 1 ⊗ₜ[S] g x := by
  simp only [reduce, LinearMap.comp_apply, LinearEquiv.coe_coe,
    show (1 : R ⧸ I) = Ideal.Quotient.mk I 1 from rfl,
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, Submodule.mapQ_apply,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk]

theorem tensor_one_surjective : Function.Surjective (fun x : M => (1 : R ⧸ I) ⊗ₜ[R] x) := by
  intro z
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule R M))
    (TensorProduct.quotTensorEquivQuotSMul M I z)
  refine ⟨x, ?_⟩
  change (1 : R ⧸ I) ⊗ₜ[R] x = z
  change Submodule.Quotient.mk x = _ at hx
  rw [← TensorProduct.quotTensorEquivQuotSMul_symm_mk, hx]
  exact (TensorProduct.quotTensorEquivQuotSMul M I).symm_apply_apply z

variable (P : ProjectiveResolution (ModuleCat.of R I))
variable (Q : ProjectiveResolution (ModuleCat.of S J))

/-- Two low-degree lifts of the semilinear ideal map. -/
structure Lifts where
  zero : P.complex.X 0 →ₛₗ[f] Q.complex.X 0
  one : P.complex.X 1 →ₛₗ[f] Q.complex.X 1
  aug : ∀ x, Q.π.f 0 (zero x) = idealMap f I J h (P.π.f 0 x)
  chain : ∀ x, Q.complex.d 1 0 (one x) = zero (P.complex.d 1 0 x)

abbrev restrict (X : ModuleCat.{u} S) := (ModuleCat.restrictScalars f).obj X
abbrev restrictMap {X Y : ModuleCat.{u} S} (g : X ⟶ Y) :=
  (ModuleCat.restrictScalars f).map g

def zeroLift : P.complex.X 0 ⟶ restrict f (Q.complex.X 0) := by
  letI : Projective (P.complex.X 0) := P.projective 0
  letI : Epi (restrictMap f (Q.π.f 0)) :=
    (ModuleCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective (Q.π.f 0)).1 inferInstance)
  exact Projective.factorThru (P.π.f 0 ≫
    ModuleCat.semilinearMapAddEquiv f (ModuleCat.of R I) (ModuleCat.of S J) (idealMap f I J h))
    (restrictMap f (Q.π.f 0))

theorem zeroLift_aug : zeroLift f I J h P Q ≫ restrictMap f (Q.π.f 0) =
    P.π.f 0 ≫ ModuleCat.semilinearMapAddEquiv f (ModuleCat.of R I) (ModuleCat.of S J) (idealMap f I J h) := by
  letI : Projective (P.complex.X 0) := P.projective 0
  letI : Epi (restrictMap f (Q.π.f 0)) :=
    (ModuleCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective (Q.π.f 0)).1 inferInstance)
  exact Projective.factorThru_comp _ _

def targetShort : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (restrictMap f (Q.complex.d 1 0)) (restrictMap f (Q.π.f 0)) (by
    rw [← Functor.map_comp, Q.complex_d_comp_π_f_zero]
    rfl)

theorem targetExact : (targetShort f J Q).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (ShortComplex.mk (Q.complex.d 1 0) (Q.π.f 0) Q.complex_d_comp_π_f_zero)).1
      (ShortComplex.exact_of_g_is_cokernel _ Q.isColimitCokernelCofork)

theorem zeroLift_cycle : (P.complex.d 1 0 ≫ zeroLift f I J h P Q) ≫
    (targetShort f J Q).g = 0 := by
  change (P.complex.d 1 0 ≫ zeroLift f I J h P Q) ≫ restrictMap f (Q.π.f 0) = 0
  rw [Category.assoc, zeroLift_aug, ← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp]

def oneLift : P.complex.X 1 ⟶ restrict f (Q.complex.X 1) := by
  letI : Projective (P.complex.X 1) := P.projective 1
  exact (targetExact f J Q).liftFromProjective
    (P.complex.d 1 0 ≫ zeroLift f I J h P Q) (zeroLift_cycle f I J h P Q)

theorem oneLift_chain : oneLift f I J h P Q ≫ restrictMap f (Q.complex.d 1 0) =
    P.complex.d 1 0 ≫ zeroLift f I J h P Q := by
  letI : Projective (P.complex.X 1) := P.projective 1
  exact (targetExact f J Q).liftFromProjective_comp _ _

def chosenLifts : Lifts f I J h P Q where
  zero := (ModuleCat.semilinearMapAddEquiv f _ _).symm (zeroLift f I J h P Q)
  one := (ModuleCat.semilinearMapAddEquiv f _ _).symm (oneLift f I J h P Q)
  aug x := by
    have e := congrArg (fun g : P.complex.X 0 ⟶ restrict f (ModuleCat.of S J) => g x)
      (zeroLift_aug f I J h P Q)
    exact e
  chain x := by
    have e := congrArg (fun g : P.complex.X 1 ⟶ restrict f (Q.complex.X 0) => g x)
      (oneLift_chain f I J h P Q)
    exact e

open GLCIdealResolution

abbrev torObj (K : Ideal R) := ((Tor (ModuleCat.{u} R) 1).obj
  (ModuleCat.of R (R ⧸ K))).obj (ModuleCat.of R (R ⧸ K))

variable (l : Lifts f I J h P Q)

/-- Reduction of the degree-one lift to the actual tensored resolution. -/
def reducedOne : (tensorResolution I P).X 1 ⟶ restrict f ((tensorResolution J Q).X 1) :=
  ModuleCat.semilinearMapAddEquiv f _ _ (reduce f I J h l.zero)

def reducedTwo : (tensorResolution I P).X 2 ⟶ restrict f ((tensorResolution J Q).X 2) :=
  ModuleCat.semilinearMapAddEquiv f _ _ (reduce f I J h l.one)

theorem reducedOne_read (x : P.complex.X 0) :
    reducedOne f I J h P Q l ((1 : R ⧸ I) ⊗ₜ[R] x) = (1 : S ⧸ J) ⊗ₜ[S] l.zero x :=
  reduce_one f I J h l.zero x

theorem reducedTwo_read (x : P.complex.X 1) :
    reducedTwo f I J h P Q l ((1 : R ⧸ I) ⊗ₜ[R] x) = (1 : S ⧸ J) ⊗ₜ[S] l.one x :=
  reduce_one f I J h l.one x

theorem reduced_chain :
    (tensorResolution I P).d 2 1 ≫ reducedOne f I J h P Q l =
    reducedTwo f I J h P Q l ≫ restrictMap f ((tensorResolution J Q).d 2 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := tensor_one_surjective I (M := P.complex.X 1) z
  change reducedOne f I J h P Q l ((tensorResolution I P).d 2 1
    ((1 : R ⧸ I) ⊗ₜ[R] x)) = (tensorResolution J Q).d 2 1
    (reducedTwo f I J h P Q l ((1 : R ⧸ I) ⊗ₜ[R] x))
  rw [tensor_in, tensor_in, reducedTwo_read]
  change reducedOne f I J h P Q l
    (((ModuleCat.of R (R ⧸ I)) ◁ P.complex.d 1 0) ((1 : R ⧸ I) ⊗ₜ[R] x)) =
      ((ModuleCat.of S (S ⧸ J)) ◁ Q.complex.d 1 0) ((1 : S ⧸ J) ⊗ₜ[S] l.one x)
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    reducedOne_read, l.chain]

/-- The standard comparison from the cokernel in the actual tensored splice to Tor. -/
def fromCoker : cokernel ((tensorResolution I P).sc' 2 1 0).f ≅ torObj I :=
  (ShortComplex.LeftHomologyData.ofHasCokernel ((tensorResolution I P).sc' 2 1 0)
    (tensor_out_zero I P)).homologyIso.symm ≪≫
  ((tensorResolution I P).homologyIsoSc' 2 1 0 (by simp) (by simp)).symm ≪≫
  ((quotientResolution I P).isoLeftDerivedObj (residueTensor I) 1).symm

theorem fromCoker_read :
    cokernel.π ((tensorResolution I P).sc' 2 1 0).f ≫ (fromCoker I P).hom = classMap I P := by
  simp only [fromCoker, classMap, Iso.trans_hom, Iso.symm_hom, Category.assoc]

instance classEpi : Epi (classMap I P) := by
  rw [← fromCoker_read]
  infer_instance

theorem class_boundary : (tensorResolution I P).d 2 1 ≫ classMap I P = 0 := by
  rw [← fromCoker_read, ← Category.assoc]
  change ((tensorResolution I P).sc' 2 1 0).f ≫
      cokernel.π ((tensorResolution I P).sc' 2 1 0).f ≫ (fromCoker I P).hom = 0
  rw [← Category.assoc, cokernel.condition, zero_comp]

theorem reduced_boundary :
    ((tensorResolution I P).sc' 2 1 0).f ≫
      (reducedOne f I J h P Q l ≫ restrictMap f (classMap J Q)) = 0 := by
  change (tensorResolution I P).d 2 1 ≫
      (reducedOne f I J h P Q l ≫ restrictMap f (classMap J Q)) = 0
  rw [← Category.assoc, reduced_chain, Category.assoc, ← Functor.map_comp,
    class_boundary]
  rfl

/-- The map on actual Tor is induced by the reduced chain map at its degree-one
cokernel, and not by transporting the conormal map. -/
def induced : torObj I ⟶ restrict f (torObj J) :=
  (fromCoker I P).inv ≫ cokernel.desc _
    (reducedOne f I J h P Q l ≫ restrictMap f (classMap J Q))
      (reduced_boundary f I J h P Q l)

theorem induced_read : classMap I P ≫ induced f I J h P Q l =
    reducedOne f I J h P Q l ≫ restrictMap f (classMap J Q) := by
  rw [← fromCoker_read, induced, Category.assoc, Iso.hom_inv_id_assoc, cokernel.π_desc]

def torMap : torObj I →ₛₗ[f] torObj J :=
  (ModuleCat.semilinearMapAddEquiv f _ _).symm (induced f I J h P Q l)

theorem torMap_one (x : P.complex.X 0) :
    torMap f I J h P Q l (classMap I P ((1 : R ⧸ I) ⊗ₜ[R] x)) =
      classMap J Q ((1 : S ⧸ J) ⊗ₜ[S] l.zero x) := by
  have e := congrArg (fun g : (tensorResolution I P).X 1 ⟶ restrict f (torObj J) =>
    g ((1 : R ⧸ I) ⊗ₜ[R] x)) (induced_read f I J h P Q l)
  change _ = classMap J Q (reducedOne f I J h P Q l ((1 : R ⧸ I) ⊗ₜ[R] x)) at e
  rw [reducedOne_read] at e
  exact e

theorem torMap_class (x : P.complex.X 0) :
    (torOneCotangentWith J Q).hom
      (torMap f I J h P Q l (classMap I P ((1 : R ⧸ I) ⊗ₜ[R] x))) =
    J.toCotangent (idealMap f I J h (P.π.f 0 x)) := by
  rw [torMap_one, classMap_one, l.aug]

theorem lift_independent (l' : Lifts f I J h P Q) :
    torMap f I J h P Q l = torMap f I J h P Q l' := by
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (classMap I P)).1 inferInstance z
  obtain ⟨x, rfl⟩ := tensor_one_surjective I (M := P.complex.X 0) v
  apply (ModuleCat.mono_iff_injective (torOneCotangentWith J Q).hom).1 inferInstance
  rw [torMap_class, torMap_class]

/-- The independently defined semilinear conormal map, by reducing the ideal map. -/
def conormalMap : I.Cotangent →ₛₗ[f] J.Cotangent :=
  Submodule.mapQ (I • (⊤ : Submodule R I)) (J • (⊤ : Submodule S J))
    (idealMap f I J h) (reduce_le f I J h (idealMap f I J h))

@[simp] theorem conormalMap_class (x : I) :
    conormalMap f I J h (I.toCotangent x) = J.toCotangent (idealMap f I J h x) := rfl

theorem conormal_natural (z : torObj I) :
    (torOneCotangentWith J Q).hom (torMap f I J h P Q l z) =
      conormalMap f I J h ((torOneCotangentWith I P).hom z) := by
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (classMap I P)).1 inferInstance z
  obtain ⟨x, rfl⟩ := tensor_one_surjective I (M := P.complex.X 0) v
  rw [torMap_class, classMap_one, conormalMap_class]

theorem comparison_independent (P' : ProjectiveResolution (ModuleCat.of R I)) :
    (torOneCotangentWith I P).hom = (torOneCotangentWith I P').hom := by
  have e := GLCIdealResolution.Mixed.diagonal_natural I P I le_rfl P'
  have q : GLCIdealResolution.Mixed.quotientMap I I le_rfl = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (show R ⧸ I from x)
    rfl
  have c : GLCIdealResolution.Mixed.cotangentMap I I le_rfl = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective I x
    rfl
  dsimp only [GLCIdealResolution.Mixed.diagonal] at e
  rw [q, CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, c, Category.comp_id] at e
  exact e.symm

theorem resolution_independent (P' : ProjectiveResolution (ModuleCat.of R I))
    (Q' : ProjectiveResolution (ModuleCat.of S J)) (l' : Lifts f I J h P' Q') :
    torMap f I J h P Q l = torMap f I J h P' Q' l' := by
  apply LinearMap.ext
  intro z
  apply (ModuleCat.mono_iff_injective (torOneCotangentWith J Q).hom).1 inferInstance
  rw [conormal_natural, comparison_independent J Q Q', conormal_natural,
    comparison_independent I P P']

/-- Identity ring map specializes to the existing actual fixed-ring diagonal map. -/
theorem fixed_ring (K : Ideal R) (hIK : I ≤ K)
    (U : ProjectiveResolution (ModuleCat.of R K))
    (ll : Lifts (RingHom.id R) I K hIK P U) (z : torObj I) :
    torMap (RingHom.id R) I K hIK P U ll z = Mixed.diagonal I K hIK z := by
  apply (ModuleCat.mono_iff_injective (torOneCotangentWith K U).hom).1 inferInstance
  rw [conormal_natural]
  have e := congrArg (fun g : torObj I ⟶ ModuleCat.of R K.Cotangent => g z)
    (Mixed.diagonal_natural I P K hIK U)
  change (torOneCotangentWith K U).hom (Mixed.diagonal I K hIK z) =
    Mixed.cotangentMap I K hIK ((torOneCotangentWith I P).hom z) at e
  rw [e]
  obtain ⟨x, hx⟩ := I.toCotangent_surjective ((torOneCotangentWith I P).hom z)
  rw [← hx, conormalMap_class, Mixed.cotangentMap_class]
  rfl

section Composition
variable {T : Type u} [CommRing T]
variable (g : S →+* T) (K : Ideal T) (hJK : J ≤ K.comap g)
variable (U : ProjectiveResolution (ModuleCat.of T K))
variable (lJK : Lifts g J K hJK Q U)
variable (hIK : I ≤ K.comap (g.comp f))
variable (lIK : Lifts (g.comp f) I K hIK P U)

theorem composition (z : torObj I) :
    torMap g J K hJK Q U lJK (torMap f I J h P Q l z) =
    torMap (g.comp f) I K hIK P U lIK z := by
  apply (ModuleCat.mono_iff_injective (torOneCotangentWith K U).hom).1 inferInstance
  rw [conormal_natural, conormal_natural, conormal_natural]
  obtain ⟨x, hx⟩ := I.toCotangent_surjective ((torOneCotangentWith I P).hom z)
  rw [← hx, conormalMap_class, conormalMap_class, conormalMap_class]
  rfl

end Composition

section Algebra
variable {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
variable (a : R →ₐ[k] S) (ha : I ≤ J.comap a)
variable (la : Lifts a.toRingHom I J ha P Q)

theorem actual_mapCotangent (z : torObj I) :
    (torOneCotangentWith J Q).hom (torMap a.toRingHom I J ha P Q la z) =
      Ideal.mapCotangent I J a ha ((torOneCotangentWith I P).hom z) := by
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (classMap I P)).1 inferInstance z
  obtain ⟨x, rfl⟩ := tensor_one_surjective I (M := P.complex.X 0) v
  rw [torMap_class, classMap_one, Ideal.mapCotangent_toCotangent]
  rfl

end Algebra

section Torus
open GLCTorusFrame GLCTorusConormal
variable (k : Type u) [Field k] (n m : ℕ) (L : W n →+ W m)

def torusMap : TorObject k n →ₛₗ[(pull k n L).toRingHom] TorObject k m :=
  torMap (pull k n L).toRingHom (ideal k n) (ideal k m) (ideal_pull k n L)
    (projectiveResolution _) (projectiveResolution _)
    (chosenLifts _ _ _ _ _ _)

theorem torusMap_read (z : TorObject k n) :
    (torOneCotangent (ideal k m)).hom (torusMap k n m L z) =
    conormalPull k n L ((torOneCotangent (ideal k n)).hom z) :=
  actual_mapCotangent _ _ _ _ _ _ _ z

theorem torusMap_matrix (z : TorObject k n) :
    axisRead k m ((torOneCotangent (ideal k m)).hom (torusMap k n m L z)) =
      weightMatrix k n L (axisRead k n ((torOneCotangent (ideal k n)).hom z)) := by
  rw [torusMap_read, matrix_on_all]

theorem torusMap_character (w : W n) :
    torusMap k n m L (torCharacter k n w) = torCharacter k m (L w) := by
  apply (ModuleCat.mono_iff_injective (torOneCotangent (ideal k m)).hom).1 inferInstance
  rw [torusMap_read, tor_character_read, character_pull, tor_character_read]

theorem torusMap_coordinate (w : W n) (i : Fin m) :
    coordinate k m i ((torOneCotangent (ideal k m)).hom (torusMap k n m L (torCharacter k n w))) =
    (L w i : k) := by
  rw [torusMap_character, tor_character_coordinate]

def squareProject : W 2 →+ W 2 where
  toFun w i := if i = 0 then 2 * w 0 else 0
  map_zero' := by funext i; split <;> simp
  map_add' v w := by funext i; by_cases e : i = 0 <;> simp [e, mul_add]

theorem squareProject_controls :
    coordinate ℚ 2 0 ((torOneCotangent (ideal ℚ 2)).hom
      (torusMap ℚ 2 2 squareProject (torCharacter ℚ 2 (axis 0)))) = 2 ∧
    torusMap ℚ 2 2 squareProject (torCharacter ℚ 2 (axis 1)) = 0 := by
  constructor
  · rw [torusMap_coordinate]
    norm_num [squareProject, axis]
  · rw [torusMap_character]
    have e : squareProject (axis 1) = 0 := by
      funext i
      fin_cases i <;> norm_num [squareProject, axis]
    rw [e]
    simp [torCharacter]

theorem shear_controls :
    coordinate ℚ 2 1 ((torOneCotangent (ideal ℚ 2)).hom
      (torusMap ℚ 2 2 shear (torCharacter ℚ 2 (axis 0)))) = 1 ∧
    coordinate ℚ 2 1 ((torOneCotangent (ideal ℚ 2)).hom
      (torusMap ℚ 2 2 inverseShear (torCharacter ℚ 2 (axis 0)))) = -1 := by
  constructor <;> rw [torusMap_coordinate]
  · norm_num [shear, axis]
  · norm_num [inverseShear, axis]

end Torus

end
end GLCIdealChange
