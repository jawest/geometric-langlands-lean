import GLCTrackIncoming
import GLCTrackTetra
import GLCHigherPrism
import GLCCospanReflection
import GLCNerveAssembly

/-! The actual fixed-apex slice and its terminal mapping simplex.
Use the opposite only on the variable parameter block. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 50000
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
abbrev N (k : Type u) [Field k] := mappingNerve (A:=ModuleCat.{u} k) k
variable (w : Track f g l) (U : Ch k)

def diagram (w : Track f g l) : Δ[2] ⟶ N k := SSet.yonedaEquiv.symm w.simplex

abbrev Joined (w : Track f g l) (U : Ch k) := reverse (fixedAt (diagram w) (Right.point U))

theorem terminal_vertex : SSet.yonedaEquiv (finalPt 2 ≫ diagram w) = Right.point T := by
  apply simplicialNerveVertices.injective
  rfl

abbrev oppositeIso :
    Cylinder.Inc (SSet.yonedaEquiv (finalPt 2 ≫ diagram w)) (Right.point U) ≅
      Right.hom (op U) (op T) :=
  Reflection.mapsIso (Reflection.nerveIso (Ch k)) (Reflection.opposite_point U)
    (by rw [terminal_vertex]; exact Reflection.opposite_point T)

def readIso : reverse (fixedAt (finalPt 2 ≫ diagram w) (Right.point U)) ≅ R T U :=
  singletonIso _ _ ≪≫ oppositeIso w U ≪≫ Right.flagsIso (op U) (op T) ≪≫
    (rightIso k U T).symm

def inspect : Joined w U ⟶ R T U :=
  Cones.revMap (trim (diagram w) (Right.point U)) ≫ (readIso w U).hom

theorem boundary : Covers (inspect w U) := by
  letI : SSet.Quasicategory (N k) := mappingNerve_quasicategory k
  exact iso_covers _ (reverse_covers (trim_covers (diagram w) (Right.point U))) (readIso w U)

theorem reindex {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Joined w U _⦋n⦌) :
    Cocones.read ((Joined w U).map θ.op x).val =
      (N k).map (both (𝟙 ⦋2⦌) (turn θ)).op (Cocones.read x.val) :=
  read_pull x.val (turn θ)

theorem walls {n : ℕ} (x : Joined w U _⦋n⦌) :
    (N k).map (front 2 n).op (Cocones.read x.val) = w.simplex ∧
    (N k).map (back 2 n).op (Cocones.read x.val) =
      (N k).map (SimplexCategory.const _ _ 0).op (Right.point U) :=
  ⟨(read_base x.val).trans (Equiv.apply_symm_apply _ _),(read_tip x.val).trans x.property⟩

end GLCFoundations.FilteredField.CoherentThree.Slice
