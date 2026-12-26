import GLCAmitsurOrdinaryVertex

/-! The based inverse proves bijectivity on actual vertex classes. The
resulting ordinary comparison is independent of the inverse and cylinders. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurOrdinary
variable {A : Type u} [CommRing A]
open GLCDKFree
open GLCFoundations.SimplicialModule (underlying)
open GLCAmitsurLoop (ds0 ds1)

section
variable {I : Type v} (C : DgModel.{u,u,v} A I) (i j : I)

theorem cylinder {e : underlying (space C i j) ⟶ underlying (space C i j)}
    (h : deforms e) (x : V C i j) :
    component C i j (e.app (op ⦋0⦌) x) = component C i j x := by
  obtain ⟨H,h₀,h₁,_⟩ := h
  let S := space C i j
  let a := (S.σ 0).hom x
  let u : (Δ[1] : SSet.{u}) _⦋1⦌ := ULift.up (𝟙 ⦋1⦌)
  refine (component_iff _ _ _ _ _).mpr ⟨H.app _ (a,u),?_,?_⟩
  · have z := congrFun (H.naturality (SimplexCategory.δ (0 : Fin 2)).op) (a,u)
    have d : (Δ[1] : SSet.{u}).δ 0 u = SSet.stdSimplex.const 1 1 (op ⦋0⦌) := by
      apply ULift.ext
      apply SimplexCategory.Hom.ext
      ext r
      fin_cases r
      rfl
    change H.app _ ((S.δ 0).hom a,(Δ[1] : SSet.{u}).δ 0 u) = _ at z
    rw [d, show (S.δ 0).hom a = x from ds0 S x] at z
    exact z.symm.trans (congrFun (NatTrans.congr_app h₁ _) x)
  · have z := congrFun (H.naturality (SimplexCategory.δ (1 : Fin 2)).op) (a,u)
    have d : (Δ[1] : SSet.{u}).δ 1 u = SSet.stdSimplex.const 1 0 (op ⦋0⦌) := by
      apply ULift.ext
      apply SimplexCategory.Hom.ext
      ext r
      fin_cases r
      rfl
    change H.app _ ((S.δ 1).hom a,(Δ[1] : SSet.{u}).δ 1 u) = _ at z
    rw [d, show (S.δ 1).hom a = x from ds1 S x] at z
    exact z.symm.trans (congrFun (NatTrans.congr_app h₀ _) x)

variable {J : Type v} (D : DgModel.{u,u,v} A J) (P : DgModel.StrictFunctor C D)

theorem send_component (x : V C i j) :
    P.hZero.map (component C i j x) =
      component D (P.obj i) (P.obj j) ((send P i j).app (op ⦋0⦌) x) := by
  apply Quotient.sound (s := D.boundarySetoid _ _)
  refine ⟨0,?_⟩
  rw [map_zero,zero_add]
  exact (send_read P i j x).symm

theorem based_bijective (h : based (send P i j)) :
    Function.Bijective (fun f : arrows C i j => P.hZero.map f) := by
  obtain ⟨v,_,l,r⟩ := h
  let Y := space D (P.obj i) (P.obj j)
  constructor
  · intro f g eq
    obtain ⟨x,rfl⟩ := onto C i j f
    obtain ⟨y,rfl⟩ := onto C i j g
    change P.hZero.map _ = P.hZero.map _ at eq
    rw [send_component,send_component,component_iff] at eq
    obtain ⟨t,h₀,h₁⟩ := eq
    rw [← cylinder C i j l x,← cylinder C i j l y,component_iff]
    refine ⟨v.app _ t,?_,?_⟩
    · have e := congrFun (v.naturality (SimplexCategory.δ (0 : Fin 2)).op) t
      change v.app _ ((Y.δ 0).hom t) = _ at e
      rw [h₀] at e
      exact e.symm
    · have e := congrFun (v.naturality (SimplexCategory.δ (1 : Fin 2)).op) t
      change v.app _ ((Y.δ 1).hom t) = _ at e
      rw [h₁] at e
      exact e.symm
  · intro g
    obtain ⟨y,rfl⟩ := onto D (P.obj i) (P.obj j) g
    refine ⟨component C i j (v.app _ y),?_⟩
    exact (send_component C i j D P _).trans (cylinder D _ _ r y)

end

variable (B : Type u) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
variable (E F : Objects A) (b : ℤ) [E.val.IsStrictlyLE b] (p : ∀ i, Projective (E.val.X i))

abbrev W := arrows (model A B) E.val F.val

def lift : arrows (source A) E F → W B E F := fun z => (strictDG A B).hZero.map z

include b p in
theorem lift_bijective : Function.Bijective (lift B E F) :=
  based_bijective _ E F _ (strictDG A B) (GLCAmitsurUnsplit.embedding_based B E F b p)

end GLCAmitsurOrdinary
