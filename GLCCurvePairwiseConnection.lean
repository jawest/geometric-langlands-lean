import GLCCurvePairwise
import GLCCurvePrincipalAdapter

/-! # Applying finite product descent to supplied affine transition matrices or maps -/

open TensorProduct GLCCurvePrincipalAdapter GLCCurveConnectionGlue
namespace GLCCurvePairwise
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

/-- Place each split free presentation in its own block of a common free module. -/
theorem pack_projective {ι : Type u} [Finite ι] (R : ι → Type v) [∀ i, CommRing (R i)]
    (M : ι → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)]
    [∀ i, Module.Finite (R i) (M i)] [∀ i, Module.Projective (R i) (M i)] :
    Module.Finite (Pack R) (Pack M) ∧ Module.Projective (Pack R) (Pack M) := by
  classical
  choose n p hp using fun i => Module.Finite.exists_fin' (R i) (M i)
  choose u hu using fun i =>
    (p i).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hp i))
  let F := (Σ i, Fin (n i)) → Pack R
  let inc : Pack M →ₗ[Pack R] F := {
    toFun x t := Pi.single t.1 (u t.1 (x t.1) t.2)
    map_add' x y := by
      funext t i
      by_cases h : i = t.1
      · subst i
        simp [F, Pack]
      · simp [F, Pack, Pi.single_eq_of_ne h]
    map_smul' b x := by
      funext t i
      by_cases h : i = t.1
      · subst i
        simp [F, Pack]
      · simp [F, Pack, Pi.single_eq_of_ne h] }
  let proj : F →ₗ[Pack R] Pack M := {
    toFun y i := p i (fun t => y ⟨i,t⟩ i)
    map_add' x y := by
      funext i
      exact map_add (p i) (fun t => x ⟨i,t⟩ i) (fun t => y ⟨i,t⟩ i)
    map_smul' b x := by
      funext i
      exact map_smul (p i) (b i) (fun t => x ⟨i,t⟩ i) }
  have h : proj.comp inc = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext i
    change p i (fun t => Pi.single i (u i (x i) t) i) = x i
    simp only [Pi.single_eq_same]
    exact LinearMap.congr_fun (hu i) (x i)
  exact ⟨Module.Finite.of_surjective proj (fun x => ⟨inc x, LinearMap.congr_fun h x⟩),
    Module.Projective.of_split inc proj h⟩

section Component
variable {A : Type u} {s : Set A} (R : s → Type u) [∀ i, CommRing (R i)]
    (M : s → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)]

/-- The projection algebra selects just the indicated summand. -/
def component (i : s) : R i ⊗[Sections R] Pack M ≃ₗ[R i] M i := by
  classical
  letI : Module (Sections R) (M i) := Module.compHom (M i) (Pi.evalRingHom R i)
  letI : IsScalarTower (Sections R) (R i) (M i) :=
    ⟨fun b c m => mul_smul (b i) c m⟩
  let p : Pack M →ₗ[Sections R] M i := {
    toFun m := m i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let q : R i ⊗[Sections R] Pack M →ₗ[R i] M i :=
    AlgebraTensorModule.lift ((LinearMap.id : R i →ₗ[R i] R i).smulRight p)
  let u : M i → R i ⊗[Sections R] Pack M := fun y => 1 ⊗ₜ[Sections R] Pi.single i y
  have hu : Function.LeftInverse u q := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [u]
    | add x y hx hy =>
      have h : ∀ a b, u (a + b) = u a + u b := fun a b => by
        simp [u, Pi.single_add, tmul_add]
      rw [map_add, h, hx, hy]
    | tmul b m =>
      have he : (Pi.single i (b • m i) : Pack M) = (Pi.single i b : Sections R) • m := by
        funext j
        by_cases h : j = i
        · subst j
          simp [Pack, Sections]
        · simp [Pack, Sections, Pi.single_eq_of_ne h]
      change (1 : R i) ⊗ₜ[Sections R] Pi.single i (b • m i) = b ⊗ₜ[Sections R] m
      rw [he, tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      change (Pi.single i b i) ⊗ₜ[Sections R] m = _
      rw [Pi.single_eq_same]
  have hv : Function.RightInverse u q := by
    intro y
    change (1 : R i) • (Pi.single i y i) = y
    rw [one_smul, Pi.single_eq_same]
  exact LinearEquiv.ofBijective q ⟨hu.injective,hv.surjective⟩

theorem component_tmul (i : s) (b : R i) (m : Pack M) :
    component R M i (b ⊗ₜ[Sections R] m) = b • m i := rfl
end Component

variable {A : Type u} [CommRing A] {s : Set A} [Finite s]
  (R : s → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  (M : s → Type w) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
  [∀ i, Module (R i) (M i)] [∀ i, IsScalarTower A (R i) (M i)]
  (T : Transitions A R M)
local notation "I" => GLCAmitsurCoaction.invariants A (Sections R) (Pack M) (datum A R M T)

def chart (i : s) : R i ⊗[A] I ≃ₗ[R i] M i :=
  (frame R (datum A R M T) i).trans (component R M i)

theorem chart_tmul (i : s) (b : R i) (m : I) :
    chart R M T i (b ⊗ₜ[A] m) = b • m.val i := by
  rw [chart, LinearEquiv.trans_apply, frame_tmul, component_tmul]

open KaehlerDifferential GLCCurveModuleGlue
variable {k : Type u} [CommRing k] [Algebra k A]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  [∀ i, Module.Finite (R i) (M i)] [∀ i, Module.Projective (R i) (M i)]

/-- Start with the original modules and their pairwise transitions.
The remaining compatibility is the connection test on double localizations
in the recovered charts. -/
theorem connection (hs : Ideal.span s = ⊤)
    (F : ∀ i, M i →+ (Ω[R i⁄k] ⊗[R i] M i)) (hF : ∀ i, Leibniz k (R i) (M i) (F i))
    (h : ∀ m : I, Matches (fun i : s => forms k A I (R i))
      (fun i => onGenerators k A I (R i) (reframe k A I (R i) (chart R M T i) (F i)) m)) :
    ∃! C, Leibniz k A I C ∧ ∀ i, Restricts C (chart R M T i) (F i) := by
  letI := product_faithful R hs
  obtain ⟨hf,hp⟩ := pack_projective R M
  obtain ⟨hfin,hproj⟩ := GLCFiniteDescent.finite_projective_invariants A (Sections R)
    (Pack M) (datum A R M T) hf hp
  obtain ⟨C,⟨hc,hpure⟩,_⟩ := effective_projective R hs (chart R M T) F hF h
  have hres := fun i => restricts_of_pure C (chart R M T i) (F i) (hpure i)
  refine ⟨C, ⟨hc,hres⟩, ?_⟩
  intro E he
  apply AddMonoidHom.ext
  intro m
  apply Module.eq_of_isLocalized_span s hs _ (fun i => forms k A I (R i))
  intro i
  exact (he.2 i m).symm.trans (hres i m)

end
end GLCCurvePairwise
