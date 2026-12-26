import GLCStageReflection

/-! Read the sign from the prescribed tetrahedral face rather than from the terminal leg. -/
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

namespace Test
open Signed Example Preadditive

theorem vanish : actual.read.comp (Cochain.ofHom e) (add_zero _) = 0 := by
  rw [show actual = bridge negId from rfl,Example.value]
  apply Cochain.ext
  intro i j h
  rw [Cochain.comp_v _ _ _ i j j h (add_zero _),Cochain.comp_v _ _ _ i j j h (add_zero _)]
  simp [e,r,proj,← HomologicalComplex.comp_f]

theorem zero_read : (tracks 0).read = actual.read := by
  unfold tracks
  rw [read_mixed,start]
  apply Cochain.ext
  intro i j h
  rw [Cochain.comp_v _ _ _ i j j h (add_zero _)]
  simp

theorem one_read : (tracks 1).read = -actual.read := by
  unfold tracks
  rw [read_mixed,next,flip,Cochain.ofHom_sub,Cochain.ofHom_add,Cochain.comp_sub,
    Cochain.comp_add,vanish,add_zero,zero_sub]
  exact congrArg Neg.neg (show actual.read.comp (Cochain.ofHom (𝟙 Y)) (add_zero _) =
    actual.read by simpa only [tracks,read_mixed,start] using zero_read)

theorem two_read : (tracks 2).read = 0 := by
  unfold tracks
  rw [read_mixed,later,vanish]

theorem signs :
    score (δ (-1) 0 (tracks 0).read) = -1 ∧ score (δ (-1) 0 (tracks 1).read) = 1 ∧
    (tracks 0).read ≠ (tracks 1).read ∧ (tracks 2).read = 0 := by
  rw [zero_read,one_read]
  exact ⟨Signed.forced actual,Signed.reverse,no_reverse actual,two_read⟩

theorem unequal : (frames 0).base ≠ (frames 1).base := by
  intro h
  have a : actual.cone (route 0) = actual.cone (route 1) := SSet.yonedaEquiv.symm.injective h
  exact signs.2.2.1 (path_visible actual (route 0) a)

theorem merge :
    Three.post e (tracks 0).path = Three.post e (tracks 1).path ∧
    actual.cone (route 0 ≫ e) = actual.cone (route 1 ≫ e) := by
  refine ⟨(change_path (homOfLE (show 0 ≤ 2 by decide))).trans (change_path step).symm,?_⟩
  rw [start,next,id_comp,fold]

end Test

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
