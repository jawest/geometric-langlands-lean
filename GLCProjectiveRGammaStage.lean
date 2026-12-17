import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! One step of an injective replacement. Embed the cokernel of the preceding cone differential into an injective. Its kernel condition enforces exactness of the cone. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open scoped ZeroObject
open Preadditive
variable {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ)

/-- At stage n, B is the preceding injective term and prev lands in cone degree n−1. -/
structure Stage (n : ℕ) where
  A : C
  B : C
  prev : A ⟶ K.X n ⊞ B
  condition : prev ≫ biprod.fst ≫ K.d n (n+1) = 0

def initial : Stage K 0 where
  A := 0
  B := 0
  prev := 0
  condition := Limits.zero_comp

variable {K} [EnoughInjectives C] {n : ℕ} (s : Stage K n)

def Stage.J := Injective.under (cokernel s.prev)

def Stage.out : K.X n ⊞ s.B ⟶ s.J :=
  cokernel.π s.prev ≫ Injective.ι _

theorem Stage.kill : s.prev ≫ s.out = 0 := by simp [Stage.out]

def Stage.step : K.X n ⊞ s.B ⟶ K.X (n+1) ⊞ s.J :=
  biprod.lift (-(biprod.fst ≫ K.d n (n+1))) s.out

theorem Stage.square : s.prev ≫ s.step = 0 := by
  apply biprod.hom_ext <;> simp [Stage.step, comp_neg, s.condition, s.kill]

def Stage.next : Stage K (n+1) where
  A := K.X n ⊞ s.B
  B := s.J
  prev := s.step
  condition := by
    change s.step ≫ biprod.fst ≫ K.d (n+1) (n+1+1) = 0
    simp [Stage.step, neg_comp]

theorem Stage.exact : (ShortComplex.mk s.prev s.step s.square).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x hx
  change x ≫ s.step = 0 at hx
  have e : x ≫ cokernel.π s.prev = 0 := by
    rw [← cancel_mono (Injective.ι (cokernel s.prev)), Category.assoc, Limits.zero_comp]
    change x ≫ s.out = 0
    have h := hx =≫ biprod.snd
    simpa [Stage.step] using h
  exact (ShortComplex.exact_cokernel s.prev).exact_up_to_refinements x e

variable (K)
def stage : ∀ n : ℕ, Stage K n
  | 0 => initial K
  | n+1 => (stage n).next

abbrev J (n : ℕ) := (stage K n).J
def insert (n : ℕ) : K.X n ⟶ J K n := biprod.inl ≫ (stage K n).out
def arrow (n : ℕ) : J K n ⟶ J K (n+1) := biprod.inr ≫ (stage K (n+1)).out

theorem out_arrow (n : ℕ) :
    (stage K n).out ≫ arrow K n = biprod.fst ≫ K.d n (n+1) ≫ insert K (n+1) := by
  have h : (stage K n).step ≫ (stage K (n+1)).out = 0 := (stage K (n+1)).kill
  rw [Stage.step, biprod.lift_eq, add_comp, neg_comp, neg_comp, neg_add_eq_zero] at h
  simp only [Category.assoc] at h
  exact h.symm

theorem arrow_arrow (n : ℕ) : arrow K n ≫ arrow K (n+1) = 0 := by
  rw [arrow]
  rw [Category.assoc, out_arrow]
  change (biprod.inr : (stage K (n+1)).B ⟶ K.X (↑(n+1 : ℕ)) ⊞ _) ≫ biprod.fst ≫
    K.d _ _ ≫ insert K (n+1+1) = 0
  simp

theorem insert_arrow (n : ℕ) : insert K n ≫ arrow K n = K.d n (n+1) ≫ insert K (n+1) := by
  rw [insert]
  rw [Category.assoc, out_arrow]
  simp

end
end GLC1.ProjectiveLine.Cartier.RGamma
