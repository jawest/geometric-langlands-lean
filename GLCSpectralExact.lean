import GLCSpectralConeInverse
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Cone triangles and exact functors out of the exterior dg model

No triangulation on the ordinary localization is assumed. The input
functor has to invert quasi-isomorphisms and exhibit the images of the
actual signed cone diagrams as distinguished triangles, using natural
shift comparisons. Postcomposition with a triangulated functor preserves
these data.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits CategoryTheory.Pretriangulated
universe v w
variable {D : Type v} [Category.{w} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

def coneBoundary (f : X ⟶ Y) : dgCone f ⟶ translated 1 X :=
  ⟨LinearMap.snd k _ _, fun _ _ h => h.2, by
    intro p
    change -X.M.act p.2 = sign k 1 • X.M.act p.2
    simp [sign], by
    intro p
    change -X.M.diff p.2 = sign k 1 • X.M.diff p.2
    simp [sign]⟩

variable (F : DG k ⥤ D)

def imageTriangle (τ : translateFunctor 1 k ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ))
    (f : X ⟶ Y) : Triangle D :=
  Triangle.mk (F.map f) (F.map (coneLeg f)) (F.map (coneBoundary f) ≫ τ.hom.app X)

structure ConeRealization where
  inverts : (qis k).IsInvertedBy F
  shift : ∀ i : ℤ, translateFunctor i k ⋙ F ≅ F ⋙ shiftFunctor D i
  distinguished : ∀ {A B : DG k} (f : A ⟶ B), imageTriangle F (shift 1) f ∈ distTriang D

variable {F} (h : ConeRealization F)

universe v' w'
variable {E : Type v'} [Category.{w'} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ i : ℤ, (shiftFunctor E i).Additive] [Pretriangulated E]

def ConeRealization.post (G : D ⥤ E) [G.CommShift ℤ] [G.IsTriangulated] :
    ConeRealization (F ⋙ G) where
  inverts := by
    intro A B f hf
    haveI := h.inverts f hf
    exact G.map_isIso (F.map f)
  shift i :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (h.shift i) G ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft F (G.commShiftIso i) ≪≫
      (Functor.associator _ _ _).symm
  distinguished := by
    intro A B f
    have e := G.map_distinguished _ (h.distinguished f)
    change Triangle.mk (G.map (F.map f)) (G.map (F.map (coneLeg f)))
      (G.map (F.map (coneBoundary f) ≫ (h.shift 1).hom.app A) ≫
        (G.commShiftIso (1 : ℤ)).hom.app (F.obj A)) ∈ distTriang E at e
    simpa only [imageTriangle,Functor.comp_map,Functor.map_comp,Iso.symm_hom,Iso.trans_hom,NatTrans.comp_app,
      Functor.associator_inv_app,Functor.associator_hom_app,isoWhiskerRight_hom,
      isoWhiskerLeft_hom,whiskerRight_app,whiskerLeft_app,Category.id_comp,Category.comp_id,
      Category.assoc] using e

include h

theorem cone_zero_iff (f : X ⟶ Y) :
    IsZero (F.obj (dgCone f)) ↔ IsIso (F.map f) :=
  (imageTriangle F (h.shift 1) f).isZero₃_iff_isIso₁ (h.distinguished f)

theorem cone_zero (f : X ⟶ Y) (hx : IsZero (F.obj X)) (hy : IsZero (F.obj Y)) :
    IsZero (F.obj (dgCone f)) :=
  (imageTriangle F (h.shift 1) f).isZero₃_of_isZero₁₂ (h.distinguished f) hx hy

theorem translate_zero_iff (i : ℤ) (A : DG k) :
    IsZero (F.obj (translated i A)) ↔ IsZero (F.obj A) := by
  have e : F.obj (translated i A) ≅ (shiftFunctor D i).obj (F.obj A) := (h.shift i).app A
  rw [e.isZero_iff,IsZero.iff_id_eq_zero,IsZero.iff_id_eq_zero,← (shiftFunctor D i).map_id,
    Functor.map_eq_zero_iff]

theorem period_iff_free :
    IsIso (F.map (periodMap k)) ↔ IsZero (F.obj (regular k)) := by
  haveI := h.inverts _ (kernelLeg_qis k)
  rw [← cone_zero_iff h,← (asIso (F.map (kernelLeg k))).isZero_iff]
  exact translate_zero_iff h 1 (regular k)

theorem period_iff_shifts :
    IsIso (F.map (periodMap k)) ↔ ∀ i : ℤ, IsZero (F.obj (translated i (regular k))) := by
  rw [period_iff_free h]
  exact ⟨fun hz i => (translate_zero_iff h i _).mpr hz,
    fun hz => (translate_zero_iff h 0 _).mp (hz 0)⟩

theorem periodSystem_iff_free :
    (periodSystem k).IsInvertedBy F ↔ IsZero (F.obj (regular k)) := by
  rw [← period_iff_free h]
  constructor
  · exact fun H => H _ (Or.inr (MorphismProperty.ofHoms.mk ()))
  · intro hs A B w hw
    rcases hw with hw|hw
    · exact h.inverts _ hw
    · cases hw
      exact hs

end
end GLCSpectral
