import GLCJetOverlapRestriction
import GLCJetOverlapSections

/-! Two restrictions of a single connection give horizontal transition matrices. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Overlap
open ChartComparison
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 200000

variable (k R A S : Type) [CommRing k] [CommRing R] [CommRing A] [CommRing S]
  [Algebra k R] [Algebra k A] [Algebra k S] [Algebra R A] [Algebra R S] [Algebra A S]
  [IsScalarTower k R A] [IsScalarTower k R S] [IsScalarTower k A S] [IsScalarTower R A S]
local notation "K" => KaehlerDifferential.map k k

theorem tower (ω : Ω[R⁄k]) : K A S (K R A ω) = K R S ω := by
  have hω : ω ∈ Submodule.span R (Set.range (D k R)) := by rw [span_range_derivation];trivial
  induction hω using Submodule.span_induction with
  | mem w h =>
    obtain ⟨a,rfl⟩ := h
    rw [map_D,map_D,map_D,IsScalarTower.algebraMap_apply R A S]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul a w _ h =>
    rw [(K R A).map_smul,(K R S).map_smul,← IsScalarTower.algebraMap_smul A a (K R A w),map_smul,h,
      ← IsScalarTower.algebraMap_smul S (algebraMap R A a),← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_smul]

variable {M : Type} [AddCommGroup M] [Module R M]
variable {m : Type} [Fintype m] [DecidableEq m]
variable (e : (A ⊗[R] M) ≃ₗ[A] (m → A))

def project (t : Ω[R⁄k] ⊗[R] M) (i : m) : Ω[S⁄k] :=
  K A S (entry k A i ((readForm k e).symm (forms k R M A t)))

omit [Fintype m] [DecidableEq m] in
theorem project_pure (w : Ω[R⁄k]) (x : M) (i : m) :
    project k R A S e (w ⊗ₜ[R] x) i = coords R A S e x i • K R S w := by
  have h : (readForm k e).symm (forms k R M A (w ⊗ₜ[R] x)) =
      K R A w ⊗ₜ[A] e (1 ⊗ₜ[R] x) := by
    apply (readForm k e).injective
    rw [LinearEquiv.apply_symm_apply]
    simp only [readForm,LinearEquiv.trans_apply,TensorProduct.congr_tmul,LinearEquiv.refl_apply,
      LinearEquiv.symm_apply_apply,AlgebraTensorModule.cancelBaseChange_tmul,one_smul]
    rfl
  rw [project,h,entry_pure,map_smul,tower,coords,IsScalarTower.algebraMap_smul]

omit [Fintype m] [DecidableEq m] [Algebra R S] [IsScalarTower k R S] [IsScalarTower R A S] in
theorem project_add (u v : Ω[R⁄k] ⊗[R] M) (i : m) :
    project k R A S e (u+v) i = project k R A S e u i + project k R A S e v i := by
  simp [project]

variable (C : M →+ (Ω[R⁄k] ⊗[R] M))
variable (E : (m → A) →+ (Ω[A⁄k] ⊗[A] (m → A)))

omit [Algebra R S] [IsScalarTower k R S] [IsScalarTower R A S] in
theorem from_global (he : Leibniz k A (m → A) E) (h : Restricts C e E) (x : M) (i : m) :
    op k S (pulled k A S E) (coords R A S e x) i = project k R A S e (C x) i := by
  rw [project,← h x,LinearEquiv.symm_apply_apply,FrameNatural.read k A E he,map_add,map_D,map_sum]
  simp only [op,coords,pulled,Matrix.map_apply,map_smul,IsScalarTower.algebraMap_smul]

variable (B : Type) [CommRing B] [Algebra k B] [Algebra R B] [Algebra B S]
  [IsScalarTower k R B] [IsScalarTower k B S] [IsScalarTower R B S]
variable (j : (B ⊗[R] M) ≃ₗ[B] (m → B))
variable (J : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B))) (H : Matrix m m S)

theorem transition (he : Leibniz k A (m → A) E) (hj : Leibniz k B (m → B) J)
    (h : Restricts C e E) (h' : Restricts C j J)
    (agree : ∀ x, H.mulVecLin (coords R A S e x) = coords R B S j x)
    (a b : m) : GraphShear.errorForm k S (pulled k A S E) (pulled k B S J) H a b = 0 := by
  apply test_generators k R A S e
  intro x i
  rw [agree,from_global k R B S j C J hj h']
  simp only [from_global k R A S e C E he h]
  generalize C x = t
  induction t using TensorProduct.induction_on with
  | zero => simp [project]
  | add u v hu hv =>
    simp only [project_add,smul_add,Finset.sum_add_distrib,hu,hv]
  | tmul w y =>
    simp only [project_pure,← agree,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Finset.sum_smul,mul_smul]

end
end GLCJet.Overlap
