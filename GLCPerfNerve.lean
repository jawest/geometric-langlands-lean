import GLCPerfCorners
import GLCPerfClosure

/-! # The full coherent nerve on perfect field complexes -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve
variable {k : Type u} [Field k]
local notation "V" => ModuleCat k
local notation "Ch" => SquareTotal.Ch k
open SimplicialCategory Square
open scoped ZeroObject
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "N" => Square.FieldNerve k
variable {A B C : CochainComplex (ModuleCat.{u} k) ℤ}

def eligible (x : N _⦋0⦌) : Prop := Good (simplicialNerveVertices (C := Ch) x)

variable (k) in
abbrev nerve : SSet.{u+1} := (full (eligible (k := k))).toSSet

variable (k) in
abbrev inclusion : nerve k ⟶ N := (full eligible).ι

theorem embedding : Emb (inclusion k) := full_emb _

theorem quasi : SSet.Quasicategory (nerve k) := by
  letI := (StableSquare.criterion k).quasi
  exact Span.Under.InnerLift.source embedding.inner

def object (a : Good A) : (nerve k) _⦋0⦌ := by
  refine ⟨StableSquare.vertex k A,?_⟩
  intro i
  have e : pt i = 𝟙 _ := by ext j : 3; exact Subsingleton.elim (α := Fin 1) _ _
  change eligible (atV (StableSquare.vertex k A) i)
  rw [atV,e,op_id,FunctorToTypes.map_id_apply]
  exact a

theorem pointed :
    Span.Under.RightInitial (object (zero (k := k))) ∧
    Square.IsFinalVertex (object (zero (k := k))) :=
  ⟨embedding.initial _ (StableSquare.criterion k).initial,
   embedding.terminal _ (StableSquare.criterion k).terminal⟩

theorem lift_span (f : A ⟶ B) (g : A ⟶ C) (a : Good A) (b : Good B) (c : Good C) :
    ∃ R : Diagram (nerve k), R ≫ inclusion k = SignedSpan.reference k f g := by
  apply lift_square
  · rw [(SignedSpan.starts k f g).1]; exact a
  · rw [(SignedSpan.starts k f g).1]; exact b
  · rw [(SignedSpan.starts k f g).2]; exact c
  unfold lo
  rw [(SignedSpan.reference_faces k f g).1,(SignedSpan.triL_faces k f g).2.1]
  exact span f g a b c

theorem lift_cospan (f : B ⟶ A) (g : C ⟶ A) (a : Good A) (b : Good B) (c : Good C) :
    ∃ R : Diagram (nerve k), R ≫ inclusion k = SignedCospan.reference k f g := by
  apply lift_square
  · unfold lo
    rw [(SignedCospan.reference_faces k f g).1,(SignedCospan.triL_faces k f g).1]
    exact cospan f g a b c
  · unfold lo
    rw [(SignedCospan.reference_faces k f g).1,(SignedCospan.triL_faces k f g).1]
    exact b
  · unfold hi
    rw [(SignedCospan.reference_faces k f g).2,(SignedCospan.triR_faces k f g).1]
    exact c
  rw [(SignedCospan.ends k f g).1]
  exact a

end GLCFoundations.PerfectNerve
