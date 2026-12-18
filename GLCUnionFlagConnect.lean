import GLCUnionFlagBend
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Coverage
variable {X P Y : SSet.{u}} {A B D E : X.Subcomplex} {Q : P.Subcomplex}
variable {s t : SimplexCategoryᵒᵖ}

variable (w : Wall A D Q Y) (v g : Total D P Y) (hv : Fits w v) (hg : Fits w g)

open Straight (wall)
include hv hg in
theorem connect [SSet.KanComplex Y] (e : Extends A D) :
    ∃ k : Total D (P ⊗ I) Y,
      (∀ t x p, k.app t (x,p,clock t 0) = v.app t (x,p)) ∧
      (∀ t x p, k.app t (x,p,clock t 1) = g.app t (x,p)) ∧
      ∀ t (x : D.obj t) p i, x.val ∈ A.obj t ∨ p ∈ Q.obj t →
        k.app t (x,p,i) = v.app t (x,p) := by
  let b t (x : D.obj t) (p : P.obj t) (i : I.obj t) :=
    if i = clock t 1 then g.app t (x,p) else v.app t (x,p)
  have one t x p : b t x p (clock t 1) = g.app t (x,p) := if_pos rfl
  have zero t x p : b t x p (clock t 0) = v.app t (x,p) :=
    if_neg (fun h : Span.clock.{u} t 0 = clock t 1 => (by decide : (0 : Fin 2) ≠ 1)
      (congrArg (fun j : I.obj t => j.down.toOrderHom 0) h))
  have const t (x : D.obj t) p i (h : x.val ∈ A.obj t ∨ p ∈ Q.obj t) :
      b t x p i = v.app t (x,p) := by
    unfold b
    split
    · exact (hg _ _ _ h).trans (hv _ _ _ h).symm
    rfl
  let r : Wall A D (wall Q) Y := {
    val := fun {t} x h z _ => b t ⟨x,h⟩ z.1 z.2
    nat := by
      intro t s f x h z l
      let u : D.obj t := ⟨x,h⟩
      obtain ⟨p,i⟩ := z
      change b s ((D : SSet).map f u) (P.map f p) (I.map f i) = Y.map f (b t u p i)
      have l' : (x ∈ A.obj t ∨ p ∈ Q.obj t) ∨ ∃ j, i = clock t j := or_assoc.mpr l
      rcases l' with h'|⟨j,rfl⟩
      · rw [const t u p i h',const s _ _ _ (h'.imp (fun a => A.map f a) (fun a => Q.map f a))]
        exact congrFun (v.naturality f) (u,p)
      change b s _ _ (clock s j) = _
      fin_cases j
      · erw [zero,zero];exact congrFun (v.naturality f) (u,p)
      erw [one,one];exact congrFun (g.naturality f) (u,p) }
  obtain ⟨k,hk⟩ := e r
  exact ⟨k,fun t x p => (hk _ x.property (p,clock t 0) (.inr (.inr ⟨0,rfl⟩))).trans (zero _ _ _),
    fun t x p => (hk _ x.property (p,clock t 1) (.inr (.inr ⟨1,rfl⟩))).trans (one _ _ _),
    fun t x p i h => (hk _ x.property (p,i) (h.imp id Or.inl)).trans (const t x p i h)⟩

end Coverage
end GLCFoundations.Spaces.Subsets
