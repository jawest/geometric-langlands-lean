import GLCFaceVertices

/-! Change a lift over the same observed vertex. The change is realized by a genuine simplicial section. -/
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

namespace EdgeWitness
variable (b : A ⟶ T) {a : A ⟶ B} {g : B ⟶ U} {l : A ⟶ U}

def plain : Track b (0 : T ⟶ U) 0 where
  path := 0
  src := by simp
  tgt := by simp

def flat (m : A ⟶ U) : Path A U := constant m

def translate (z : Track a g l) : Track b (0 : T ⟶ U) (l - a ≫ g) where
  path := z.path - flat (a ≫ g)
  src := by
    have e : ((mappingModule k A U).δ 1).hom (flat (a ≫ g)) =
        (vertexHomEquiv k A U).symm (a ≫ g) := by
      rw [← mappingSimplicialCategory_vertex k]
      exact constant_face (a ≫ g) 1
    rw [map_sub,z.src,e,map_sub]
  tgt := by
    have e : ((mappingModule k A U).δ 0).hom (flat (a ≫ g)) =
        (vertexHomEquiv k A U).symm (a ≫ g) := by
      rw [← mappingSimplicialCategory_vertex k]
      exact constant_face (a ≫ g) 0
    rw [map_sub,z.tgt,e,sub_self,Limits.comp_zero,map_zero]

theorem other (d : Frame T 1) (h : SSet.yonedaEquiv d.base = edge b)
    (z : Track a g l) (ne : a ≫ g ≠ l) (s : R T U ⟶ d.space U) :
    ∃ t : R T U ⟶ d.space U, t ≫ d.observe U = 𝟙 _ ∧ s ≠ t := by
  by_contra bad
  have fixed (x : d.space U _⦋0⦌) : s.app _ ((d.observe U).app _ x) = x := by
    obtain ⟨t,ht,e⟩ := prescribe (d.cover U) (fun _ : Unit => x) (fun _ _ _ => rfl)
    have eq : s = t := by
      by_contra ne
      exact bad ⟨t,ht,ne⟩
    rw [eq]
    exact e ()
  let v := plain (U:=U) b
  let w := translate b z
  have hn : (0 : A ⟶ U) ≠ l - a ≫ g := fun a => ne (sub_eq_zero.mp a.symm).symm
  apply distinct d b h v w hn
  exact (fixed _).symm.trans ((congrArg (s.app _) (equal d b h v w)).trans (fixed _))

end EdgeWitness

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
