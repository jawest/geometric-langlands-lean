import GLCTerminalTetra
import GLCTerminalCut
import GLCSwitchReflect

/-! Extend an alternative edge section to an ambient section before restricting the other faces. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
variable {U V W Q : Ch k} {w : Track f g l}


namespace Moving
variable {p n : ℕ}

namespace Frame.Cut

def onFiber {d : Frame T p} {e : Frame T n} (a : Cut d e) (U : Ch k) :
    fixedAt d.base (Right.point U) ⟶ fixedAt e.base (Right.point U) where
  app _ x := ⟨(Cocones.restrict a.arrow a.front).app _ x.val,x.property⟩
  naturality _ _ _ := rfl

theorem cover_of_closure {d : Frame T p} {e : Frame T n} (a : Cut d e)
    (c : FiniteSubcomplex.Envelope.Closure a.arrow) (U : Ch k) : Covers (a.restrict U) := by
  letI : SSet.Quasicategory (N k) := mappingNerve_quasicategory k
  have h := FiniteSubcomplex.Envelope.covers c a.front
  apply reverse_covers (f:=a.onFiber U)
  constructor
  · intro x
    obtain ⟨b,q⟩ := h.point x.val
    have z := congrArg ((target e.base).app _) q
    exact ⟨⟨b,z.trans x.property⟩,Subtype.ext q⟩
  intro m w x eq
  obtain ⟨b,hb,q⟩ := h.lift (w.map (Cylinder.fiber (target d.base) (Right.point U)).ι)
    x.val (fun j => congrArg Subtype.val (eq j))
  have z := congrArg ((target e.base).app _) q
  exact ⟨⟨b,z.trans x.property⟩,fun j => Subtype.ext (hb j),Subtype.ext q⟩

theorem lift_section {d : Frame T p} {e : Frame T n} (a : Cut d e)
    (c : FiniteSubcomplex.Envelope.Closure a.arrow)
    (t : R T U ⟶ e.space U) (h : t ≫ e.observe U = 𝟙 _) :
    ∃ s : R T U ⟶ d.space U, s ≫ d.observe U = 𝟙 _ ∧ s ≫ a.restrict U = t := by
  obtain ⟨r,w⟩ := (a.cover_of_closure c U).section_exists
  have l : (t ≫ r) ≫ a.restrict U = t := by rw [assoc,w,comp_id]
  exact ⟨t ≫ r,by rw [← a.observe U,← assoc,l,h],l⟩

end Frame.Cut

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
