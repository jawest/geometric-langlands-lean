import GLCProjectiveNilFramesRead
import GLCProjectiveNilFramesPull

/-! Horizontal lifting for the signed two-chart presentation. The reduced trivialization is a supplied module-sheaf isomorphism. Its chart gauges are extracted from that isomorphism. -/

open CategoryTheory AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.NilFrames
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial NilGauge
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

open Cubic TwoChart

variable {t : (LaurentPolynomial R)ˣ}

/-- The map on signed form targets uses the very same multipliers. -/
def formMap (f : glued (line t) ≅ glued (line 1)) : glued (form t) ≅ glued (form 1) :=
  onForms (transition f)

theorem formMap_read (f : glued (line t) ≅ glued (line 1)) :
    Cubic.read (formMap f) = Cubic.read f := by
  rw [show Cubic.read (formMap f) =
    factors (Cubic.read f Side.zero) (Cubic.read f Side.infinity) from read_iso (form_square (transition f))]
  funext i
  cases i <;> rfl

theorem regular (f : glued (line t) ≅ glued (line 1)) :
    ∃! w, Compatible t w := by
  have e := (congrArg logarithmic (transition f)).trans (logarithmic_product _ _)
  refine ⟨potentials (Cubic.read f Side.zero)⁻¹ (Cubic.read f Side.infinity),?_,?_⟩
  · exact (compatible_iff _ _).mpr e.symm
  · intro w h
    apply Weight.detect_forms R
    exact ((compatible_iff _ _).mp h).trans e

variable {w : R[X] × R[X]}

/-- Equality with the potentials of the prescribed reduced map, including
the negative sign in the infinity frame. -/
theorem reduce_forms (surj : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ))
    (f : glued (line (overlap φ t)) ≅ glued (line 1)) (h : Compatible t w) :
    (w.1.map φ, w.2.map φ) =
      potentials (Cubic.read f Side.zero)⁻¹ (Cubic.read f Side.infinity) := by
  obtain ⟨a,b,e,ha,hb⟩ := lift_pair φ surj nil (transition f)
  have he : w = potentials a⁻¹ b := by
    apply Weight.detect_forms R
    rw [(compatible_iff _ _).mp h,e,logarithmic_product]
  rw [he,chart_potentials,map_inv,ha,hb]

theorem horizontal_lift (k : Type u) [Field k] [Algebra k R]
    (surj : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ))
    (f : glued (line (overlap φ t)) ≅ glued (line 1)) (c : Rˣ)
    (hc : scalar φ c = origin (Cubic.read f Side.zero)) (h : Compatible t w) :
    ∃! p : (glued (line t) ≅ glued (line 1)) × (glued (form t) ≅ glued (form 1)),
      Horizontal k h Cubic.trivial p.1 p.2 ∧ Restricts φ p.1 f ∧
      Restricts φ p.2 (formMap f) ∧ Cubic.read p.1 = Cubic.read p.2 ∧
      origin (Cubic.read p.1 Side.zero) = c := by
  obtain ⟨⟨a,b⟩,⟨e,ha,hb,o⟩,_⟩ := lift_framed φ surj nil (transition f) c hc
  have l : Cubic.read (onLine e) = factors a b := read_iso (line_square e)
  have r : Cubic.read (onForms e) = factors a b := read_iso (form_square e)
  have g (i : Side.{u}) : chart φ (factors a b i) = Cubic.read f i := by
    cases i
    · exact ha
    · exact hb
  have j : origin (Cubic.read (onLine e) Side.zero) = c := by rw [l]; exact o
  refine ⟨(onLine e,onForms e),⟨horizontal k h e,restricts_of_read _ _ _ ?_,
    restricts_of_read _ _ _ ?_,l.trans r.symm,j⟩,?_⟩
  · change ∀ i, chart φ (Cubic.read (onLine e) i) = _
    rw [l]
    exact g
  · change ∀ i, chart φ (Cubic.read (onForms e) i) = _
    rw [r,formMap_read]
    exact g
  · rintro ⟨m,n⟩ ⟨_,_,_,hm,ho⟩
    change Cubic.read m = Cubic.read n at hm
    change origin (Cubic.read m Side.zero) = c at ho
    exact Prod.ext (framed_unique m (onLine e) (ho.trans j.symm))
      (framed_unique n (onForms e) (by rw [← hm,r,ho]; exact o.symm))

/-- No potential or lift at the origin is required for existence.
The zero-chart normalization in horizontal_lift specifies the remaining scalar. -/
theorem lift_reduced (k : Type u) [Field k] [Algebra k R]
    (surj : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ))
    (f : glued (line (overlap φ t)) ≅ glued (line 1)) :
    ∃ (z : R[X] × R[X]) (h : Compatible t z)
      (g : glued (line t) ≅ glued (line 1)) (l : glued (form t) ≅ glued (form 1)),
      (∀ w, Compatible t w → w = z) ∧
      (z.1.map φ, z.2.map φ) =
        potentials (Cubic.read f Side.zero)⁻¹ (Cubic.read f Side.infinity) ∧
      Horizontal k h Cubic.trivial g l ∧ Restricts φ g f ∧ Restricts φ l (formMap f) ∧
      Cubic.read g = Cubic.read l := by
  obtain ⟨_,_,e,_,_⟩ := lift_pair φ surj nil (transition f)
  obtain ⟨z,h,unique⟩ := regular (onLine e)
  obtain ⟨c,hc⟩ := scalar_surjective φ surj nil (origin (Cubic.read f Side.zero))
  obtain ⟨⟨g,l⟩,⟨hg,hl,hf,he,_⟩,_⟩ := horizontal_lift φ k surj nil f c hc h
  exact ⟨z,h,g,l,unique,reduce_forms φ surj nil f h,hg,hl,hf,he⟩

end
end GLC1.ProjectiveLine.NilFrames
