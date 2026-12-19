import GLCChainRectMark
import GLCChainRectBase
import GLCChainRectMotion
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

variable {m : ℕ}
local notation "N" => LinearPost.nerve k

/-- One prism at the indicated slot. Its moving edge is a path
projection and its restriction off that slot is stationary. -/
def Move (h : m < n) (U T : N _⦋n+1⦌) : Prop :=
  ∃ H : Box n ⟶ N,
    atTime n 0 ≫ H = SSet.yonedaEquiv.symm U ∧
    atTime n 1 ≫ H = SSet.yonedaEquiv.symm T ∧
    (∀ {l} (f : ⦋l⦌ ⟶ ⦋n+1⦌), (∀ i, (f.toOrderHom i).val ≠ m+1) → Stationary H f) ∧
    (m = 0 → (N).map (lead n).op U = edge (first ((N).map (ear n).op T))) ∧
    ∃ (Y Z : Obj k) (g : Y ⟶ Z),
      column (index h) ≫ H = SSet.yonedaEquiv.symm (edge (proj g)) ∧ IsIso (gen (proj g))

/-- A finite string of actual prisms from the final diagram to the
current one. Exactly n-m internal vertices remain to be processed. -/
inductive Run (n : ℕ) : ℕ → N _⦋n+1⦌ → N _⦋n+1⦌ → Prop
  | stop (T : N _⦋n+1⦌) : Run n n T T
  | next {m : ℕ} {V U T : N _⦋n+1⦌} (h : m < n) (p : Move h U T)
      (r : Run n (m+1) V U) : Run n m V T

theorem advance {m : ℕ} (h : m ≤ n) (F : Family N) (f : FaceOn F (row n m).support)
    (s : StrictOn F (old n m)) :
    ∃ D : ComposableArrows (Obj k) (n+1),
      Run n m (strict D) (F.val (row n m).y ((f _).mpr (Finset.Subset.refl _))) := by
  rcases h.eq_or_lt with e|l
  · subst m
    obtain ⟨D,b⟩ := witness s (row n n) (done n) ((f _).mpr (Finset.Subset.refl _))
    rw [b]
    exact ⟨D,.stop _⟩
  obtain ⟨L,a,b,c,v⟩ := (next_slot l).step f s
  have ha : L.dom (row n (m+1)).support := L.down a row_sub
  let G := L.trim _ ha
  have g : FaceOn G (row n (m+1)).support := fun _ => Iff.rfl
  have w : StrictOn G (old n (m+1)) := narrow v ha old_sub (Finset.filter_subset _ _)
  obtain ⟨D,r⟩ := advance (m:=m+1) (Nat.succ_le_of_lt l) G g w
  refine ⟨D,.next l ?_ r⟩
  refine ⟨prism L a,(ends L a).1,?_,fun u hu => stationary L a u hu,mark l f a c,
    _,_,short12 ((next_slot l).input f),moving l f a c,proj_iso _⟩
  exact (ends L a).2.trans (congrArg SSet.yonedaEquiv.symm
    (b.2 _ ((f _).mpr (Finset.Subset.refl _)) _))
termination_by n-m

theorem rectify (T : N _⦋n+1⦌) :
    ∃ D : ComposableArrows (Obj k) (n+1), Run n 0 (strict D) T := by
  let F := (row n 0).diagram T
  have f : FaceOn F (row n 0).support := fun _ => Iff.rfl
  obtain ⟨D,r⟩ := advance (Nat.zero_le n) F f (initial f)
  exact ⟨D,(row n 0).recover T ▸ r⟩

end GLCFoundations.ChainRect
