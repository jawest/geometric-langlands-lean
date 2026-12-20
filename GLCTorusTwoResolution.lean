import GLCIdealChange
import GLCIdealShift
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ZeroObject TensorProduct

namespace GLCTorusTwoResolution
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open GLCTorusFrame GLCTorusConormal
variable (k : Type u) [Field k]

abbrev A := R k 2
abbrev I := ideal k 2
def U : A k := χ k (axis 0 : W 2) - 1
def V : A k := χ k (axis 1 : W 2) - 1

theorem U_mem : U k ∈ I k := (equation k 2 (axis 0)).property
theorem V_mem : V k ∈ I k := (equation k 2 (axis 1)).property

theorem U_ne_zero : U k ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  have hn : (axis 0 : W 2) ≠ 0 := by
    intro e
    have h := congrFun e 0
    norm_num [axis] at h
  change Finsupp.single (axis 0) (1 : k) = Finsupp.single (0 : W 2) 1 at eq
  have h := congrArg (fun f : W 2 →₀ k => f (axis 0)) eq
  simp [Finsupp.single_apply, Ne.symm hn] at h

theorem V_ne_zero : V k ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  have hn : (axis 1 : W 2) ≠ 0 := by
    intro e
    have h := congrFun e 1
    norm_num [axis] at h
  change Finsupp.single (axis 1) (1 : k) = Finsupp.single (0 : W 2) 1 at eq
  have h := congrArg (fun f : W 2 →₀ k => f (axis 1)) eq
  simp [Finsupp.single_apply, Ne.symm hn] at h

/-- Weights whose monomial is one modulo a given ideal form an additive subgroup. -/
def congrWeights (J : Ideal (A k)) : AddSubgroup (W 2) where
  carrier := {w | χ k w - 1 ∈ J}
  zero_mem' := by rw [Set.mem_setOf_eq, χ_zero, sub_self]; exact J.zero_mem
  add_mem' {x y} hx hy := by
    change χ k (x+y) - 1 ∈ J
    rw [χ_add]
    have eq : χ k x * χ k y - 1 = χ k x * (χ k y - 1) + (χ k x - 1) := by ring
    rw [eq]
    exact J.add_mem (J.mul_mem_left _ hy) hx
  neg_mem' {x} hx := by
    change χ k (-x) - 1 ∈ J
    have e : χ k (-x) * χ k x = 1 := by rw [← χ_add, neg_add_cancel, χ_zero]
    have eq : χ k (-x) - 1 = -(χ k (-x) * (χ k x - 1)) := by rw [mul_sub, mul_one, e]; ring
    rw [eq]
    exact J.neg_mem (J.mul_mem_left _ hx)

theorem weight_split (w : W 2) : w = w 0 • axis 0 + w 1 • axis 1 := by
  funext i
  fin_cases i <;> simp [axis]

def eraseX : W 2 →+ W 2 where
  toFun w := w 1 • axis 1
  map_zero' := by simp
  map_add' v w := by change (v 1 + w 1) • axis 1 = _; rw [add_zsmul]

def specialize : A k →ₐ[k] A k := pull k 2 eraseX

theorem specialize_χ (w : W 2) : specialize k (χ k w) = χ k (eraseX w) :=
  pull_χ k 2 eraseX w

theorem eraseX_axis0 : eraseX (axis 0) = 0 := by simp [eraseX, axis]
theorem eraseX_axis1 : eraseX (axis 1) = axis 1 := by simp [eraseX, axis]

theorem specialize_U : specialize k (U k) = 0 := by
  rw [U, map_sub, specialize_χ, eraseX_axis0, χ_zero, map_one, sub_self]

theorem specialize_V : specialize k (V k) = V k := by
  rw [V, map_sub, specialize_χ, eraseX_axis1, map_one]

theorem specialize_diff (a : A k) : a - specialize k a ∈ Ideal.span {U k} := by
  induction a using AddMonoidAlgebra.induction_on with
  | hM w =>
    change χ k w - specialize k (χ k w) ∈ Ideal.span {U k}
    rw [specialize_χ]
    have h : w 0 • axis 0 ∈ congrWeights k (Ideal.span {U k}) :=
      (congrWeights k (Ideal.span {U k})).zsmul_mem (Ideal.subset_span (Set.mem_singleton _)) _
    have e : w = w 0 • axis 0 + eraseX w := weight_split w
    nth_rewrite 1 [e]
    rw [χ_add]
    rw [show χ k (w 0 • axis 0) * χ k (eraseX w) - χ k (eraseX w) =
      χ k (eraseX w) * (χ k (w 0 • axis 0) - 1) by ring]
    exact Ideal.mul_mem_left _ _ h
  | hadd a b ha hb =>
    rw [map_add, show a + b - (specialize k a + specialize k b) =
      (a - specialize k a) + (b - specialize k b) by ring]
    exact Ideal.add_mem _ ha hb
  | hsmul c a ha =>
    rw [map_smul, ← smul_sub]
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ (algebraMap k (A k) c) ha

theorem specialize_kernel : RingHom.ker (specialize k).toRingHom = Ideal.span {U k} := by
  apply le_antisymm
  · intro a ha
    change specialize k a = 0 at ha
    simpa only [ha, sub_zero] using specialize_diff k a
  · rw [Ideal.span_le]
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact specialize_U k

theorem aug_diff (a : A k) :
    a - algebraMap k (A k) (augmentation k 2 a) ∈ Ideal.span {U k, V k} := by
  induction a using AddMonoidAlgebra.induction_on with
  | hM w =>
    change χ k w - algebraMap k (A k) (augmentation k 2 (χ k w)) ∈ _
    rw [augmentation_χ, map_one]
    have hu : axis 0 ∈ congrWeights k (Ideal.span {U k, V k}) :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hv : axis 1 ∈ congrWeights k (Ideal.span {U k, V k}) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h := (congrWeights k (Ideal.span {U k, V k})).add_mem
      ((congrWeights k (Ideal.span {U k, V k})).zsmul_mem hu (w 0))
      ((congrWeights k (Ideal.span {U k, V k})).zsmul_mem hv (w 1))
    rwa [← weight_split] at h
  | hadd a b ha hb =>
    rw [map_add, map_add, show a + b - (algebraMap k (A k) (augmentation k 2 a) +
      algebraMap k (A k) (augmentation k 2 b)) =
      (a - algebraMap k (A k) (augmentation k 2 a)) +
      (b - algebraMap k (A k) (augmentation k 2 b)) by ring]
    exact Ideal.add_mem _ ha hb
  | hsmul c a ha =>
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, ← mul_sub]
    exact Ideal.mul_mem_left _ _ ha

theorem ideal_span : I k = Ideal.span {U k, V k} := by
  apply le_antisymm
  · intro a ha
    change augmentation k 2 a = 0 at ha
    simpa only [ha, map_zero, sub_zero] using aug_diff k a
  · rw [Ideal.span_le]
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact U_mem k
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact V_mem k

theorem regular_pair (b : A k) (h : V k * b ∈ Ideal.span {U k}) :
    b ∈ Ideal.span {U k} := by
  rw [← specialize_kernel] at h ⊢
  change specialize k (V k * b) = 0 at h
  change specialize k b = 0
  rw [map_mul, specialize_V] at h
  exact (mul_eq_zero.mp h).resolve_left (V_ne_zero k)

/-- The ordered syzygy has the exterior sign (-v,u). -/
def syzygy : A k →ₗ[A k] A k × A k where
  toFun c := (-V k * c, U k * c)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by
    change (-V k * (r*x), U k * (r*x)) = (r*(-V k*x), r*(U k*x))
    congr 1 <;> ring

def generators : A k × A k →ₗ[A k] I k where
  toFun p := ⟨U k * p.1 + V k * p.2,
    (I k).add_mem ((I k).mul_mem_right _ (U_mem k)) ((I k).mul_mem_right _ (V_mem k))⟩
  map_add' p q := by
    apply Subtype.ext
    change U k * (p.1+q.1) + V k * (p.2+q.2) =
      (U k*p.1+V k*p.2)+(U k*q.1+V k*q.2)
    ring
  map_smul' r p := by
    apply Subtype.ext
    change U k*(r*p.1)+V k*(r*p.2) = r*(U k*p.1+V k*p.2)
    ring

theorem syzygy_injective : Function.Injective (syzygy k) := by
  intro c d h
  exact mul_left_cancel₀ (U_ne_zero k) (congrArg Prod.snd h)

theorem generators_surjective : Function.Surjective (generators k) := by
  intro z
  have hz : (z : A k) ∈ Ideal.span {U k, V k} := by rw [← ideal_span]; exact z.property
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp hz
  refine ⟨(a,b), Subtype.ext ?_⟩
  change U k*a + V k*b = (z : A k)
  simpa only [mul_comm (U k) a, mul_comm (V k) b] using h

theorem syzygy_exact : Function.Exact (syzygy k) (generators k) := by
  rintro ⟨a,b⟩
  constructor
  · intro h
    have e : U k*a + V k*b = 0 := congrArg Subtype.val h
    have hV : V k*b ∈ Ideal.span {U k} := by
      rw [show V k*b = -(U k*a) by linear_combination e]
      exact (Ideal.span {U k}).neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (regular_pair k b hV)
    have ea : a = -(V k*c) := by
      apply mul_left_cancel₀ (U_ne_zero k)
      rw [hc] at e
      linear_combination e
    exact ⟨c, Prod.ext (by change -V k*c = a; rw [ea, neg_mul]) (by exact hc.symm)⟩
  · rintro ⟨c,hc⟩
    rw [← hc]
    apply Subtype.ext
    change U k*(-V k*c)+V k*(U k*c)=0
    ring

namespace TwoTerm
variable {B X Y Z : Type u} [CommRing B] [AddCommGroup X] [Module B X]
  [AddCommGroup Y] [Module B Y] [AddCommGroup Z] [Module B Z]
variable (D : X →ₗ[B] Y) (q : Y →ₗ[B] Z)

def terms : ℕ → ModuleCat.{u} B
  | 0 => ModuleCat.of B Y
  | 1 => ModuleCat.of B X
  | _ + 2 => 0

def arrow : ∀ n : ℕ, terms (B:=B) (X:=X) (Y:=Y) (n+1) ⟶ terms (B:=B) (X:=X) (Y:=Y) n
  | 0 => ModuleCat.ofHom D
  | _ + 1 => 0

def complex : ChainComplex (ModuleCat.{u} B) ℕ :=
  ChainComplex.of (terms (B:=B) (X:=X) (Y:=Y)) (arrow D) fun _ => zero_comp

theorem first : (complex D).d 1 0 = ModuleCat.ofHom D :=
  ChainComplex.of_d _ _ _ 0

theorem higher (n : ℕ) : (complex D).d (n+2) (n+1) = 0 :=
  ChainComplex.of_d _ _ _ (n+1)

theorem exact_pos (h : Function.Injective D) (n : ℕ) : (complex D).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  cases n with
  | zero =>
    apply (ShortComplex.exact_iff_mono _ (higher D 0)).mpr
    change Mono ((complex D).d 1 0)
    rw [first]
    exact (ModuleCat.mono_iff_injective _).mpr h
  | succ n => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)

def projectiveResolution [Projective (ModuleCat.of B X)] [Projective (ModuleCat.of B Y)]
    (h : Function.Injective D) (e : Function.Exact D q) (s : Function.Surjective q) :
    ProjectiveResolution (ModuleCat.of B Z) where
  complex := complex D
  projective := by
    rintro (_|_|n)
    · exact inferInstanceAs (Projective (ModuleCat.of B Y))
    · exact inferInstanceAs (Projective (ModuleCat.of B X))
    · exact (isZero_zero _).projective
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom q, by
    rw [first]
    apply ModuleCat.hom_ext
    exact LinearMap.ext e.apply_apply_eq_zero⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr s⟩
      apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      change Function.Exact ((complex D).d 1 0).hom q
      rw [first]
      exact e
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact exact_pos D h n
      · apply ChainComplex.exactAt_succ_single_obj⟩

def H₁ (F : ModuleCat.{u} B ⥤ ModuleCat.{u} B) [F.Additive]
    (h : F.map (ModuleCat.ofHom D) = 0) :
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex D)).homology 1 ≅
    F.obj (ModuleCat.of B X) := by
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex D)
  have hf : K.d 2 1 = 0 := by
    rw [show K.d 2 1 = F.map ((complex D).d 2 1) from rfl, higher D 0, F.map_zero]
  have hg : K.d 1 0 = 0 := by
    rw [show K.d 1 0 = F.map ((complex D).d 1 0) from rfl, first,h]
  exact (K.homologyIsoSc' 2 1 0 (by simp) (by simp)) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros (K.sc' 2 1 0) hf hg).homologyIso

theorem H_higher_zero (F : ModuleCat.{u} B ⥤ ModuleCat.{u} B) [F.Additive] (n : ℕ) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex D)).homology (n+2)) := by
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex D)
  apply (K.exactAt_iff_isZero_homology _).1
  rw [HomologicalComplex.exactAt_iff' _ (n+3) (n+2) (n+1) (by simp) (by simp)]
  exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (isZero_zero _))

end TwoTerm

def idealResolution : ProjectiveResolution (ModuleCat.of (A k) (I k)) := by
  letI : Projective (ModuleCat.of (A k) (A k)) := IsProjective.iff_projective.mp inferInstance
  letI : Projective (ModuleCat.of (A k) (A k × A k)) := IsProjective.iff_projective.mp inferInstance
  exact TwoTerm.projectiveResolution (syzygy k) (generators k)
    (syzygy_injective k) (syzygy_exact k) (generators_surjective k)

open GLCIdealResolution

abbrev residueObj := ModuleCat.of (A k) (A k ⧸ I k)

theorem syzygy_reduced_zero : (residueTensor (I k)).map (ModuleCat.ofHom (syzygy k)) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  obtain ⟨c,rfl⟩ := GLCIdealChange.tensor_one_surjective (I k) (M:=A k) t
  change (((residueObj k) ◁ ModuleCat.ofHom (syzygy k)) ((1 : A k ⧸ I k) ⊗ₜ[A k] c)) = 0
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  apply (TensorProduct.quotTensorEquivQuotSMul (A k × A k) (I k)).injective
  change TensorProduct.quotTensorEquivQuotSMul _ _ (Ideal.Quotient.mk (I k) 1 ⊗ₜ[A k] syzygy k c) =
    TensorProduct.quotTensorEquivQuotSMul (A k × A k) (I k) 0
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, map_zero,
    Submodule.Quotient.mk_eq_zero]
  have h₁ : V k • ((-c,0) : A k × A k) ∈ I k • (⊤ : Submodule (A k) (A k × A k)) :=
    Submodule.smul_mem_smul (V_mem k) Submodule.mem_top
  have h₂ : U k • ((0,c) : A k × A k) ∈ I k • (⊤ : Submodule (A k) (A k × A k)) :=
    Submodule.smul_mem_smul (U_mem k) Submodule.mem_top
  have e : syzygy k c = V k • ((-c,0) : A k × A k) + U k • ((0,c) : A k × A k) := by
    ext <;> simp [syzygy, smul_eq_mul]
  rw [e]
  exact Submodule.add_mem _ h₁ h₂

/-- Actual Mathlib Tor₂ at the rank-two torus augmentation is the residue module. -/
def torTwo :
    ((Tor (ModuleCat.{u} (A k)) 2).obj (residueObj k)).obj (residueObj k) ≅ residueObj k :=
  Shift.dimensionShift (I k) (idealResolution k) (residueObj k) 0 ≪≫
    (idealResolution k).isoLeftDerivedObj (residueTensor (I k)) 1 ≪≫
    TwoTerm.H₁ (syzygy k) (residueTensor (I k)) (syzygy_reduced_zero k) ≪≫
    (ρ_ (residueObj k))

/-- The two-generator augmentation resolution has no terms beyond degree two. -/
theorem tor_higher_zero (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} (A k)) (n+3)).obj (residueObj k)).obj (residueObj k)) := by
  let e := Shift.dimensionShift (I k) (idealResolution k) (residueObj k) (n+1)
  let e' := (idealResolution k).isoLeftDerivedObj (residueTensor (I k)) (n+2)
  exact (TwoTerm.H_higher_zero (syzygy k) (residueTensor (I k)) n).of_iso (e ≪≫ e')

theorem augmentation_surj : Function.Surjective (augmentation k 2) := by
  intro x
  exact ⟨algebraMap k (A k) x, (augmentation k 2).commutes x⟩

/-- The residue ring in the Tor₂ computation really is the base field. -/
def residueField : (A k ⧸ I k) ≃+* k :=
  RingHom.quotientKerEquivOfSurjective (f := (augmentation k 2).toRingHom) (augmentation_surj k)

theorem residueField_mk (x : A k) :
    residueField k (Ideal.Quotient.mk (I k) x) = augmentation k 2 x := rfl

theorem residue_nonzero : (1 : A k ⧸ I k) ≠ 0 := by
  intro h
  have h' : (1 : A k) ∈ I k := (Ideal.Quotient.eq_zero_iff_mem).1 h
  change augmentation k 2 1 = 0 at h'
  rw [map_one] at h'
  exact one_ne_zero h'

/-- A pure tensor in the top free summand, identified with the actual Tor₂ class. -/
def topTensorToTor : (residueTensor (I k)).obj (ModuleCat.of (A k) (A k)) ⟶
    ((Tor (ModuleCat.{u} (A k)) 2).obj (residueObj k)).obj (residueObj k) :=
  (TwoTerm.H₁ (syzygy k) (residueTensor (I k)) (syzygy_reduced_zero k)).inv ≫
    ((idealResolution k).isoLeftDerivedObj (residueTensor (I k)) 1).inv ≫
    (Shift.dimensionShift (I k) (idealResolution k) (residueObj k) 0).inv

theorem topTensor_read :
    topTensorToTor k ≫ (torTwo k).hom = (ρ_ (residueObj k)).hom := by
  simp only [topTensorToTor, torTwo, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]

def topClass : ((Tor (ModuleCat.{u} (A k)) 2).obj (residueObj k)).obj (residueObj k) :=
  topTensorToTor k ((1 : A k ⧸ I k) ⊗ₜ[A k] (1 : A k))

theorem topClass_read : (torTwo k).hom (topClass k) = 1 := by
  have e := congrArg (fun g : (residueTensor (I k)).obj (ModuleCat.of (A k) (A k)) ⟶ residueObj k =>
    g ((1 : A k ⧸ I k) ⊗ₜ[A k] (1 : A k))) (topTensor_read k)
  change (torTwo k).hom (topClass k) = (ρ_ (residueObj k)).hom
    ((1 : A k ⧸ I k) ⊗ₜ[A k] (1 : A k)) at e
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at e
  exact e

theorem topClass_nonzero : topClass k ≠ 0 := by
  intro h
  have e := topClass_read k
  rw [h, map_zero] at e
  exact residue_nonzero k e.symm

theorem torTwo_nonzero :
    ¬ IsZero (((Tor (ModuleCat.{u} (A k)) 2).obj (residueObj k)).obj (residueObj k)) := by
  intro h
  have hz : IsZero (residueObj k) := h.of_iso (torTwo k).symm
  have e := hz.eq_of_src (𝟙 (residueObj k)) (0 : residueObj k ⟶ residueObj k)
  exact residue_nonzero k (congrArg (fun f : residueObj k ⟶ residueObj k => f 1) e)

end
end GLCTorusTwoResolution
