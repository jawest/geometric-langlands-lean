import GLCMatchingDetection
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

namespace Rational
open Wide.Rational (Big flag mapped tracks)
open FiberCone.Cospan (line)
open Capped (Closed)

abbrev domains {w : Bounds Big} (c : Closed w) (i : Fin 2) :=
  piece c (request i).1

/-- The two signed grid flags have the same boundary. Both are missing
from both prescribed pieces and both occur in the extension. -/
theorem regression (l : ℕ → Big) :
    (¬ ∀ a : Big, ∃ n, a ≤ l n) ∧
    ∃ (b : ConeData Wide.Rational.coherent 0) (w : Bounds Big) (c : Closed w),
      IsColimitVertex Wide.Rational.coherent b ∧
      (∀ i, vertex (seed i) ∈ (domains c i).obj _) ∧
      ∃ (h : ∀ i, Stable c.cap (domains c i)) (q : ConeData (Probe.piece Wide.Rational.coherent w) 0)
        (e : ConeData (Probe.piece Wide.Rational.coherent w) 1), IsColimitVertex (Probe.piece Wide.Rational.coherent w) q ∧
        (under _).δ 1 e = q ∧ (under _).δ 0 e = seen (part w) b ∧ Realizes line b h q e ∧
      ∃ z z' : (part w : SSet) _⦋2⦌,
        (∀ i, z.val ∉ (domains c i).obj _ ∧ z'.val ∉ (domains c i).obj _) ∧
        (∀ i, Spaces.nerve.δ i (mapped.app _ z.val) = Spaces.nerve.δ i (mapped.app _ z'.val)) ∧
        mapped.app _ z.val ≠ mapped.app _ z'.val ∧
        ∃ H : (Δ[2] : SSet) ⟶ Out (seen (part w) (Overlap.mapped line b)) (seen (part w) (Overlap.mapped line b)),
          (∀ i, H ≫ shrink _ _ (h i).sub =
            (identity (P := (Δ[2] : SSet)) (∂Δ[2]) (Overlap.mapped line b) (domains c)).val i) ∧
          ∀ t x, (H.app t x).val.cells.app _ z ≠ (H.app t x).val.cells.app _ z' := by
  letI := FieldStages.filtered (Set ℕ)
  letI := Spaces.quasicategory.{0}
  obtain ⟨no,same,diff,b,hb,_⟩ := tracks l
  obtain ⟨r,u⟩ := Windows.exhaust (op ⦋2⦌) (flag 1 0)
  obtain ⟨s,v⟩ := Windows.exhaust (op ⦋2⦌) (flag 0 1)
  obtain ⟨w,c,d,k,h,q,e,hq,a,t,j⟩ := finite_windows noTop request (r ⊔ s) b
  let z : (part w : SSet) _⦋2⦌ := ⟨_,Windows.increasing (le_sup_left.trans d) _ u⟩
  let z' : (part w : SSet) _⦋2⦌ := ⟨_,Windows.increasing (le_sup_right.trans d) _ v⟩
  obtain ⟨H,_,p,g⟩ := control (d := mapped) (z := z) (z' := z') h (Overlap.mapped line b) diff
  exact ⟨no,b,w,c,hb,fun i => k i _ (seed_mem i),h,q,e,hq,a,t,j line,z,z',fun i =>
    ⟨missing c i flags.1,missing c i flags.2⟩,same,diff,H,p,g⟩

end Rational

end GLCFoundations.FilteredField.Matching
