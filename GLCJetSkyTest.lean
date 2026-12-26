import GLCJetSkyReduction

namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
open GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 120000
variable [CharZero k]
local notation "F" => ambient k
local notation "B" => Standard.ProjLine k

/-- The square-zero ideal, viewed over standard Proj via the split projection. -/
def nilOnLine : (Standard.ProjLine k).Modules := nilModule k (forgetJet k)

def skyscraper : nilOnLine k ≅ skyModule k (forgetJet k) := linearIso k (forgetJet k)

def onThickening : nilModule k (𝟙 F) ≅ skyModule k (𝟙 F) := linearIso k (𝟙 F)

omit [CharZero k] in
/-- The action at the marked stalk sends polynomials to their value at zero. -/
theorem chart_value (p : P) :
    Incidence.reduce k (readLocal k (StructureSheaf.toStalk Q (mark k) (keep k p))) =
    p.eval 0 := by
  have h := readLocal_on k (keep k p)
  exact (congrArg (Incidence.reduce k) h).trans (DFunLike.congr_fun (origin_keep k) p)

local notation "N" => Standard.patch k 0
local notation "S" => Standard.patch k 1
local notation "π" => forgetJet k

def northValue : atoms k (π ⁻¹ᵁ N) ≃+ k := identify k _ (north_mem k)

theorem south_zero : Subsingleton (atoms k (π ⁻¹ᵁ S)) :=
  missing k _ (south_miss k)

theorem laurent_zero : Subsingleton (atoms k (π ⁻¹ᵁ (N ⊓ S))) :=
  missing k _ (fun h => south_miss k h.2)

/-- Both actual restrictions to the intersection of the reciprocal opens vanish. -/
theorem glue_zero (x : atoms k (π ⁻¹ᵁ N)) (y : atoms k (π ⁻¹ᵁ S)) :
    restrictNil k π (homOfLE (show N ⊓ S ≤ N from inf_le_left)) x = 0 ∧
    restrictNil k π (homOfLE (show N ⊓ S ≤ S from inf_le_right)) y = 0 :=
  ⟨(laurent_zero k).elim _ _,(laurent_zero k).elim _ _⟩

theorem signs :
    write k (π ⁻¹ᵁ N) 1 ≠ write k (π ⁻¹ᵁ N) (-1) ∧
    restrictNil k π (homOfLE (show N ⊓ S ≤ N from inf_le_left)) (write k _ 1) =
      restrictNil k π (homOfLE (show N ⊓ S ≤ N from inf_le_left)) (write k _ (-1)) := by
  refine ⟨fun h => ?_,(laurent_zero k).elim _ _⟩
  have e := congrArg (value k _ (north_mem k)) h
  rw [val_write,val_write] at e
  norm_num at e

/-- The two lifts over the same closed residue point have different ordinary fibers. -/
theorem contrast :
    (reduced k ≫ π = 𝟙 _) ∧
    (reduced k).ker = (ambient k).nilradical ∧
    (∀ U : (ambient k).Opens, ∀ x y : atoms k U, x.val * y.val = 0) ∧
    Nonempty (nilOnLine k ≅ skyModule k π) ∧
    Infiber.sectionMap k ≫ pullback.snd _ _ = 𝟙 _ ∧
    AlgebraicGeometry.IsReduced (Standard.ProjLine k) ∧
    IsPullback (standardZero k) (Standard.structureMap k ≫ Infiber.closed k)
      (moment k) (Infiber.testMap k) ∧
    (∀ s : sp D ⟶ pullback (moment k) (Infiber.testMap k), s ≫ pullback.snd _ _ ≠ 𝟙 _) :=
  ⟨retraction k,reduction_kernel k,square_zero k,⟨skyscraper k⟩,
    (Infiber.upper_section k).2,line_reduced k,Infiber.diagonal_fiber k,Infiber.no_section k⟩

end
end GLCJet.Sky
