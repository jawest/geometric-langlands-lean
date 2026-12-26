import GLCJetFlagGlue
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
set_option synthInstance.maxHeartbeats 120000
local notation "sp" A:max => Spec (CommRingCat.of A)

/-- Adjoining a variable commutes with base change. -/
theorem poly_square {A D : Type u} [CommRing A] [CommRing D] (f : A →+* D) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
      (CommRingCat.ofHom (Polynomial.C : D →+* Polynomial D))
      (CommRingCat.ofHom (Polynomial.mapRingHom f)) := by
  have w : CommRingCat.ofHom f ≫ CommRingCat.ofHom Polynomial.C =
      CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom (Polynomial.mapRingHom f) :=
    CommRingCat.hom_ext (RingHom.ext fun _ => (Polynomial.map_C f).symm)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (Polynomial.eval₂RingHom s.inl.hom (s.inr.hom Polynomial.X)))
    ?_ ?_ ?_)
  · intro s; exact CommRingCat.hom_ext (RingHom.ext fun _ => Polynomial.eval₂_C _ _)
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change Polynomial.eval₂ s.inl.hom (s.inr.hom Polynomial.X)
        (Polynomial.map f (Polynomial.C a)) = s.inr.hom (Polynomial.C a)
      rw [Polynomial.map_C,Polynomial.eval₂_C]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a
    · change Polynomial.eval₂ s.inl.hom (s.inr.hom Polynomial.X)
        (Polynomial.map f Polynomial.X) = s.inr.hom Polynomial.X
      rw [Polynomial.map_X,Polynomial.eval₂_X]
  · intro s m h₁ h₂
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) a).trans
        (Polynomial.eval₂_C s.inl.hom (s.inr.hom Polynomial.X)).symm
    · have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₂) Polynomial.X
      change m.hom (Polynomial.map f Polynomial.X) = s.inr.hom Polynomial.X at h
      rw [Polynomial.map_X] at h
      exact h.trans (Polynomial.eval₂_X s.inl.hom (s.inr.hom Polynomial.X)).symm

variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)
local notation "P" => Polynomial k
local notation "B" => Polynomial S

def coneBase : sp S ⟶ sp k := Spec.map (CommRingCat.ofHom (algebraMap k S))
def baseChange : sp B ⟶ sp P := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k S)))
def drop : sp B ⟶ sp S := Spec.map (CommRingCat.ofHom (Polynomial.C : S →+* B))
def cut : sp (Coord k b) ⟶ sp B := Spec.map (CommRingCat.ofHom (out k b))

omit [CharZero k] in
theorem chart_product : IsPullback (drop k) (baseChange k) (coneBase k) (Sections.chartBase k) :=
  isPullback_Spec_map_isPushout _ _ _ _ (poly_square (algebraMap k S))

omit [CharZero k] in
theorem cut_closed : IsClosedImmersion (cut k b) :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mk_surjective)

omit [CharZero k] in
theorem cut_cone :
    cut k b ≫ drop k = Spec.map (CommRingCat.ofHom (cone k b)) := by
  rw [cut,drop,← Spec.map_comp,← CommRingCat.ofHom_comp]; rfl

omit [CharZero k] in
theorem cut_slope :
    cut k b ≫ baseChange k = Spec.map (CommRingCat.ofHom (direction k b)) := by
  rw [cut,baseChange,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : (out k b).comp (Polynomial.mapRingHom (algebraMap k S)) = direction k b := by
    apply Polynomial.ringHom_ext
    · intro a
      change out k b (Polynomial.map (algebraMap k S) (Polynomial.C a)) = _
      rw [Polynomial.map_C,direction_C]; rfl
    · change out k b (Polynomial.map (algebraMap k S) Polynomial.X) = _
      rw [Polynomial.map_X,direction_X]; rfl
  rw [e]

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
