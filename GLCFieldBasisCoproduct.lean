import GLCFieldPerfect
import GLCDerivedCoproduct
import Mathlib.Data.Int.Interval

/-!
# Decompositions into one-term field complexes

A graded basis presents a zero-differential cochain complex as an actual
coproduct of one-term field complexes. The universal property is proved
against arbitrary target complexes, not just split ones. Exact coefficient
coproducts then transport this presentation to ordinary localization.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

set_option warningAsError true

universe u

namespace GLCFoundations

variable {k : Type u} [Field k]

private abbrev fieldBasisCh (k : Type u) [Field k] :=
  CochainComplex (ModuleCat.{u} k) ℤ

local notation "Ch" => fieldBasisCh k
local notation "K₀" => ModuleCat.of k k
local notation "c" => ComplexShape.up ℤ

/-- The field placed in cochain degree `i`. -/
noncomputable abbrev fieldTerm (k : Type u) [Field k] (i : ℤ) : fieldBasisCh k :=
  (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) i).obj (ModuleCat.of k k)

variable {I : ℤ → Type u} {V : ℤ → ModuleCat.{u} k}

private noncomputable def fieldVectorMap {M : ModuleCat.{u} k} (v : M) : K₀ ⟶ M :=
  ModuleCat.ofHom ((LinearMap.id : k →ₗ[k] k).smulRight v)

private theorem fieldVectorMap_one {M : ModuleCat.{u} k} (v : M) :
    (fieldVectorMap v).hom 1 = v := by
  simp [fieldVectorMap, LinearMap.smulRight_apply]

private theorem fieldMap_ext {M : ModuleCat.{u} k} {f g : K₀ ⟶ M}
    (h : f.hom 1 = g.hom 1) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.hom x = g.hom x
  simpa only [smul_eq_mul, mul_one, LinearMap.map_smul] using
    (show f.hom (x • (1 : k)) = g.hom (x • (1 : k)) by rw [map_smul, map_smul, h])

/-- The chain map placing a basis vector in the corresponding degree. -/
noncomputable def fieldBasisLeg (B : ∀ i, Basis (I i) k (V i)) (s : Sigma I) :
    fieldTerm k s.1 ⟶ zeroDifferentialComplex V :=
  mkHomFromSingle (fieldVectorMap (B s.1 s.2)) (fun _ _ => comp_zero)

/-- The coproduct cocone given by the graded basis. -/
noncomputable def fieldBasisCofan (B : ∀ i, Basis (I i) k (V i)) :
    Cofan (fun s : Sigma I => fieldTerm k s.1) :=
  Cofan.mk _ (fieldBasisLeg B)

private noncomputable def fieldReadLeg {T : Ch} {i : ℤ} (f : fieldTerm k i ⟶ T) : T.X i :=
  ((singleObjXSelf c i K₀).inv ≫ f.f i).hom 1

private theorem fieldReadLeg_cycle {T : Ch} {i j : ℤ} (f : fieldTerm k i ⟶ T) : (T.d i j).hom (fieldReadLeg f) = 0 := by
  have h := f.comm i j
  change f.f i ≫ T.d i j = 0 ≫ f.f j at h
  rw [zero_comp] at h
  have hc : ((singleObjXSelf c i K₀).inv ≫ f.f i) ≫ T.d i j = 0 := by
    rw [assoc, h, comp_zero]
  exact congrArg (fun m : K₀ ⟶ T.X j => m.hom 1) hc

private noncomputable def fieldBasisDesc
    (B : ∀ i, Basis (I i) k (V i)) {T : Ch}
    (f : ∀ s : Sigma I, fieldTerm k s.1 ⟶ T) :
    zeroDifferentialComplex V ⟶ T where
  f i := ModuleCat.ofHom ((B i).constr ℕ (fun a => fieldReadLeg (f ⟨i, a⟩)))
  comm' i j _ := by
    change _ ≫ T.d i j = 0 ≫ _
    rw [zero_comp]
    apply ModuleCat.hom_ext
    apply (B i).ext
    intro a
    change (T.d i j).hom (((B i).constr ℕ (fun b => fieldReadLeg (f ⟨i, b⟩))) (B i a)) = 0
    rw [Basis.constr_basis]
    exact fieldReadLeg_cycle (f ⟨i, a⟩)

private theorem fieldBasisDesc_fac (B : ∀ i, Basis (I i) k (V i)) {T : Ch}
    (f : ∀ s : Sigma I, fieldTerm k s.1 ⟶ T) (s : Sigma I) :
    fieldBasisLeg B s ≫ fieldBasisDesc B f = f s := by
  rcases s with ⟨i, a⟩
  apply from_single_hom_ext
  change (fieldBasisLeg B ⟨i, a⟩).f i ≫ (fieldBasisDesc B f).f i = (f ⟨i, a⟩).f i
  apply (cancel_epi (singleObjXSelf c i K₀).inv).mp
  rw [fieldBasisLeg, mkHomFromSingle_f, ← assoc, ← assoc, Iso.inv_hom_id, id_comp]
  apply fieldMap_ext
  change ((B i).constr ℕ (fun b => fieldReadLeg (f ⟨i, b⟩))) ((fieldVectorMap (B i a)).hom 1)
    = fieldReadLeg (f ⟨i, a⟩)
  rw [fieldVectorMap_one, Basis.constr_basis]

private theorem fieldBasisLeg_hom_ext (B : ∀ i, Basis (I i) k (V i)) {T : Ch}
    (f g : zeroDifferentialComplex V ⟶ T)
    (h : ∀ s : Sigma I, fieldBasisLeg B s ≫ f = fieldBasisLeg B s ≫ g) :
    f = g := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply (B i).ext
  intro a
  have hh := congrArg (fun m : fieldTerm k i ⟶ T => m.f i) (h ⟨i, a⟩)
  change (fieldBasisLeg B ⟨i, a⟩).f i ≫ f.f i = (fieldBasisLeg B ⟨i, a⟩).f i ≫ g.f i at hh
  rw [fieldBasisLeg, mkHomFromSingle_f, assoc, assoc, cancel_epi] at hh
  have he := congrArg (fun m : K₀ ⟶ T.X i => m.hom 1) hh
  change (f.f i).hom ((fieldVectorMap (B i a)).hom 1) =
    (g.f i).hom ((fieldVectorMap (B i a)).hom 1) at he
  rw [fieldVectorMap_one (B i a)] at he
  exact he

/-- The chosen basis cocone is a coproduct in the category of complexes. -/
noncomputable def fieldBasisCofanIsColimit (B : ∀ i, Basis (I i) k (V i)) :
    IsColimit (fieldBasisCofan B) :=
  mkCofanColimit _ (fun t => fieldBasisDesc B t.inj)
    (fun t s => fieldBasisDesc_fac B t.inj s)
    (fun t _ hm => fieldBasisLeg_hom_ext B _ _ (fun s => (hm s).trans
      (fieldBasisDesc_fac B t.inj s).symm))

/-- The basis index of a split bounded finite free complex is finite. -/
theorem fieldRankBasis_finite (r : ℤ → ℕ)
    (h : ∃ lo hi : ℤ, ∀ i : ℤ, i < lo ∨ hi < i → r i = 0) :
    Finite (Σ i : ℤ, ULift.{u} (Fin (r i))) := by
  obtain ⟨lo, hi, hz⟩ := h
  let bound (s : Σ i : ℤ, ULift.{u} (Fin (r i))) : s.1 ∈ Finset.Icc lo hi := by
    have hn : r s.1 ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt s.2.down.isLt)
    have hb : ¬ (s.1 < lo ∨ hi < s.1) := fun b => hn (hz s.1 b)
    rw [Finset.mem_Icc]
    omega
  let f (s : Σ i : ℤ, ULift.{u} (Fin (r i))) :
      Σ i : Finset.Icc lo hi, ULift.{u} (Fin (r i.1)) := ⟨⟨s.1, bound s⟩, s.2⟩
  let g (s : Σ i : Finset.Icc lo hi, ULift.{u} (Fin (r i.1))) :
      Σ i : ℤ, ULift.{u} (Fin (r i)) := ⟨s.1.1, s.2⟩
  have hg : Function.LeftInverse g f := fun _ => rfl
  exact Finite.of_injective f hg.injective

section Derived

variable [HasDerivedCategory.{u} (ModuleCat.{u} k)]

local notation "Q" => DerivedCategory.Q (C := ModuleCat k)

/-- This coproduct is preserved by the ordinary localization. -/
noncomputable def fieldBasisCofanDerivedIsColimit (B : ∀ i, Basis (I i) k (V i)) :
    IsColimit ((Q).mapCocone (fieldBasisCofan B)) := by
  letI : PreservesColimitsOfShape (Discrete (Sigma I)) Q := derivedQ_preservesCoproducts
  exact isColimitOfPreserves Q (fieldBasisCofanIsColimit B)

/-- A split representative of `X` with chosen bases exhibits `X` as a
coproduct, one copy of the field for each basis vector in each degree. -/
noncomputable def fieldDerivedBasisPresentation (X : DerivedCategory (ModuleCat k))
    (e : (Q).obj (zeroDifferentialComplex V) ≅ X)
    (B : ∀ i, Basis (I i) k (V i)) :
    IsColimit (Cofan.mk X (fun s : Sigma I => (Q).map (fieldBasisLeg B s) ≫ e.hom)) := by
  let T := Discrete.functor (fun s : Sigma I => fieldTerm k s.1) ⋙ Q
  let S := Discrete.functor (fun s : Sigma I => (Q).obj (fieldTerm k s.1))
  let β : T ≅ S := Discrete.natIso (fun _ => Iso.refl _)
  let t := Cofan.mk X (fun s : Sigma I => (Q).map (fieldBasisLeg B s) ≫ e.hom)
  refine (IsColimit.precomposeHomEquiv β t) ?_
  refine IsColimit.ofIsoColimit (fieldBasisCofanDerivedIsColimit B) (Cocones.ext e ?_)
  rintro ⟨s⟩
  change (Q).map (fieldBasisLeg B s) ≫ e.hom =
    𝟙 _ ≫ ((Q).map (fieldBasisLeg B s) ≫ e.hom)
  rw [id_comp]

/-- Every derived object over a field is a (possibly infinite) coproduct of one-term fields. -/
theorem fieldDerived_hasBasisPresentation (X : DerivedCategory (ModuleCat k)) :
    ∃ I : ℤ → Type u, ∃ legs : ∀ s : Sigma I, (Q).obj (fieldTerm k s.1) ⟶ X,
      Nonempty (IsColimit (Cofan.mk X legs)) := by
  letI := Localization.essSurj Q (HomologicalComplex.quasiIso (ModuleCat k) c)
  let K := (Q).objPreimage X
  let e := fieldDerivedCohomologyModelIso K ≪≫ (Q).objObjPreimageIso X
  let I (i : ℤ) : Type u := ↥(Basis.ofVectorSpaceIndex k (K.homology i))
  let B (i : ℤ) : Basis (I i) k (K.homology i) := Basis.ofVectorSpace k (K.homology i)
  exact ⟨I, _, ⟨fieldDerivedBasisPresentation X e B⟩⟩

/-- A perfect object over a field is a finite coproduct of one-term fields. The
index and the decomposition are chosen, and the cofan has point exactly `X`. -/
theorem fieldPerfect_hasFiniteBasisPresentation (X : DerivedCategory (ModuleCat k))
    (h : FieldPerfect X) :
    ∃ I : ℤ → Type u, Finite (Sigma I) ∧
      ∃ legs : ∀ s : Sigma I, (Q).obj (fieldTerm k s.1) ⟶ X,
        Nonempty (IsColimit (Cofan.mk X legs)) := by
  obtain ⟨r, hr, ⟨e⟩⟩ := (fieldPerfect_iff_rankComplex X).mp h
  let I (i : ℤ) := ULift.{u} (Fin (r i))
  let V (i : ℤ) : ModuleCat.{u} k := ModuleCat.of k (Fin (r i) → k)
  let B (i : ℤ) : Basis (I i) k (V i) :=
    (Pi.basisFun k (Fin (r i))).reindex Equiv.ulift.symm
  exact ⟨I, fieldRankBasis_finite r hr, _, ⟨fieldDerivedBasisPresentation X e B⟩⟩

end Derived

end GLCFoundations
