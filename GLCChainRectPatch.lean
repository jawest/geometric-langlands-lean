import GLCChainRectFill
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

variable {F G H : Family S}

/-- A face with exactly the indicated vertices. -/
def FaceOn (F : Family S) (A : Finset ℕ) := ∀ U, F.dom U ↔ U ⊆ A

def Family.trim (F : Family S) (A : Finset ℕ) (h : F.dom A) : Family S where
  dom U := U ⊆ A
  down a b := b.trans a
  val x a := F.val x (F.down h a)
  nat l x a := F.nat l x (F.down h a)

theorem Family.trim_le (F : Family S) (h : F.dom A) : (F.trim A h).Extends F :=
  ⟨fun a => F.down h a,fun _ _ _ => rfl⟩

def Family.map (F : Family S) {K : SSet.{u}} (f : S ⟶ K) : Family K where
  dom := F.dom
  down a b := F.down a b
  val x h := f.app _ (F.val x h)
  nat l x h := by rw [F.nat]; exact FunctorToTypes.naturality _ _ f l _

theorem Family.merge_more (a : F.Agree G) (b : F.Agree H) (c : G.Agree H) :
    (F.merge G a).Agree H := by
  intro t x h l
  rcases h with v|v
  · exact ((Family.merge_left a).2 x v _).trans (b x v l)
  exact ((Family.merge_right a).2 x v _).trans (c x v l)

theorem miss {x : ℕ} (a : U ⊆ insert x A) (b : ¬ U ⊆ A) : x ∈ U := by
  by_contra h
  exact b (fun i v => (Finset.mem_insert.mp (a v)).resolve_left (fun e => h (e ▸ v)))

theorem outside (h : ¬ U ⊆ A) : ∃ i ∈ U, i ∉ A := by
  by_contra e
  exact h (fun i a => by by_contra b; exact e ⟨i,a,b⟩)

/-- The previous prefix P contains the tip w and all earlier vertices.
The new label j is placed before the unprocessed vertex q. -/
structure Slot (A P : Finset ℕ) (p j q w : ℕ) : Prop where
  old : P ⊆ A
  fresh : j ∉ A
  prev : p ∈ P
  tip : w ∈ P
  next : q ∈ A
  fromLeft : p < j
  toRight : j < q
  last : q < w
  left : ∀ x ∈ P, x ≤ p ∨ x = w
  right : ∀ x ∈ A, x ∉ P → q ≤ x

variable {P : Finset ℕ}

theorem prefix_fill [SSet.Quasicategory S] (s : Slot A P p j q w) (f : FaceOn F P)
    (g : FaceOn G {p,j,w}) (e : F.Agree G) :
    ∃ L : Family S, F.Extends L ∧ G.Extends L ∧ L.dom (insert j P) := by
  have pv : Pivot (F.merge G e) (insert j P) p := by
    refine ⟨Finset.mem_insert_of_mem s.prev,?_,?_⟩
    · intro U _ a
      rcases a with a|a
      · exact .inl ((f _).mpr (Finset.insert_subset s.prev ((f _).mp a)))
      exact .inr ((g _).mpr (Finset.insert_subset (by simp) ((g _).mp a)))
    intro U sub out
    have hj := miss sub (fun h => out (.inl ((f _).mpr h)))
    obtain ⟨i,u,ne⟩ := outside (A:={p,j,w}) (U:=U) (fun h => out (.inr ((g _).mpr h)))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    have hi := s.left i ((Finset.mem_insert.mp (sub u)).resolve_left ne.2.1)
    exact ⟨i,u,j,hj,lt_of_le_of_ne (hi.resolve_right ne.2.2) ne.1,s.fromLeft⟩
  obtain ⟨L,l,b,_⟩ := saturate pv
  exact ⟨L,(Family.merge_left e).trans l,(Family.merge_right e).trans l,b⟩

end GLCFoundations.ChainRect
