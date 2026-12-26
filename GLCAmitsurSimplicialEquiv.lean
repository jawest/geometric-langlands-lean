import GLCDKInverse
import GLCAmitsurAllChange

/-! Center the inverse and both cylinders at zero. The result concerns
simplicial sets. Linearity of the returning map is not required. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex
open CategoryTheory.Abelian.DoldKan (N)
open GLCFoundations.AlexanderWhitney
open GLCFoundations.SimplicialModule (underlying)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCDKFree
variable {R : Type u} [CommRing R]
open MonoidalCategory
variable {X Y : SM R}

def center (v : underlying Y ⟶ underlying X) : underlying Y ⟶ underlying X where
  app t y := (show X.obj t from v.app t y) - (show X.obj t from v.app t (0 : Y.obj t))
  naturality := by
    intro i j θ
    funext y
    have e (a : Y.obj i) : v.app j (Y.map θ a) = X.map θ (v.app i a) :=
      congrFun (v.naturality θ) a
    have z := e 0
    rw [map_zero] at z
    change (show X.obj j from v.app j (Y.map θ y)) - (show X.obj j from v.app j (0 : Y.obj j)) =
      (X.map θ).hom ((show X.obj i from v.app i y) - (show X.obj i from v.app i (0 : Y.obj i)))
    rw [map_sub,e,z]

abbrev value (H : underlying X ⊗ Δ[1] ⟶ underlying X)
    (t : SimplexCategoryᵒᵖ) (x : X.obj t) (i : (Δ[1] : SSet.{u}).obj t) : X.obj t :=
  H.app t (x,i)

def adjust (H : underlying X ⊗ Δ[1] ⟶ underlying X) :
    underlying X ⊗ Δ[1] ⟶ underlying X where
  app t z := value H t z.1 z.2 - value H t 0 z.2
  naturality := by
    intro i j θ
    funext z
    have e (x : X.obj i) :
        value H j (X.map θ x) ((Δ[1] : SSet.{u}).map θ z.2) = X.map θ (value H i x z.2) :=
      congrFun (H.naturality θ) (x,z.2)
    have w := e 0
    rw [map_zero] at w
    change value H j (X.map θ z.1) ((Δ[1] : SSet.{u}).map θ z.2) -
      value H j 0 ((Δ[1] : SSet.{u}).map θ z.2) =
      (X.map θ).hom (value H i z.1 z.2 - value H i 0 z.2)
    rw [map_sub,e,w]

def deforms (e : underlying X ⟶ underlying X) : Prop :=
  ∃ H : underlying X ⊗ Δ[1] ⟶ underlying X, endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 1 ≫ H = e ∧
    ∀ t i, value H t 0 i = 0

theorem deforms_center {e : underlying X ⟶ underlying X}
    {H : underlying X ⊗ Δ[1] ⟶ underlying X}
    (h₀ : endAt _ 0 ≫ H = 𝟙 _) (h₁ : endAt _ 1 ≫ H = e) :
    deforms (center e) := by
  refine ⟨adjust H,?_,?_,?_⟩
  · apply NatTrans.ext
    funext t x
    have a (z : X.obj t) : value H t z (SSet.stdSimplex.const 1 0 t) = z :=
      congrFun (NatTrans.congr_app h₀ t) z
    change value H t x (SSet.stdSimplex.const 1 0 t) -
      value H t 0 (SSet.stdSimplex.const 1 0 t) = x
    rw [a,a,sub_zero]
  · apply NatTrans.ext
    funext t x
    have a (z : X.obj t) : value H t z (SSet.stdSimplex.const 1 1 t) = e.app t z :=
      congrFun (NatTrans.congr_app h₁ t) z
    change value H t x (SSet.stdSimplex.const 1 1 t) -
      value H t 0 (SSet.stdSimplex.const 1 1 t) = _
    rw [a,a]; rfl
  · intro t i
    exact sub_self (value H t 0 i)

def based (f : X ⟶ Y) : Prop :=
  ∃ v : underlying Y ⟶ underlying X, (∀ t, v.app t (0 : Y.obj t) = (0 : X.obj t)) ∧
    deforms (forgetMap f ≫ v) ∧ deforms (v ≫ forgetMap f)

theorem based_of_quasi (f : X ⟶ Y) (h : QuasiIso (N.map f)) : based f := by
  obtain ⟨v,⟨H,a,b⟩,⟨K,c,d⟩⟩ := equivalence f h
  refine ⟨center v,fun t => sub_self (show X.obj t from v.app t (0 : Y.obj t)),?_,?_⟩
  · have e : forgetMap f ≫ center v = center (forgetMap f ≫ v) := by
      apply NatTrans.ext
      funext t x
      change (show X.obj t from v.app t (f.app t x)) - (show X.obj t from v.app t (0 : Y.obj t)) =
        (show X.obj t from v.app t (f.app t x)) - (show X.obj t from v.app t (f.app t (0 : X.obj t)))
      rw [map_zero]
    rw [e]
    exact deforms_center a b
  · have e : center v ≫ forgetMap f = center (v ≫ forgetMap f) := by
      apply NatTrans.ext
      funext t x
      exact map_sub (f.app t).hom (v.app t x) (v.app t (0 : Y.obj t))
    rw [e]
    exact deforms_center c d

end GLCDKFree

namespace GLCDKFree
open GLCAmitsurRoof
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {L M T : ZCh A} [L.IsStrictlyGE 0] [M.IsStrictlyGE 0] [T.IsStrictlyGE 0]

theorem simplicial (ε : B →ₗ[A] A) (hε : ε 1 = 1)
    (a : ℤ) [L.IsStrictlyLE a] (p : ∀ i, Projective (L.X i))
    (b : ℤ) [M.IsStrictlyLE b] (q : ∀ i, Projective (M.X i))
    (r : L ⟶ M) [QuasiIso r] :
    GLCDKFree.based (GLCAmitsurLong.pre r T B) :=
  GLCDKFree.based_of_quasi _ (GLCAmitsurAll.invariant ε hε a p b q r)

end GLCDKFree
