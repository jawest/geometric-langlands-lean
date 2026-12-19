import GLCChainRectPatch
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

variable {P : Finset ℕ} {F G H : Family S}

/-- The old chain F, the extended prefix G and the local comparison
tetrahedron H suffice. No data beyond the three overlaps is needed. -/
theorem insert_step [SSet.Quasicategory S] (s : Slot A P p j q w)
    (f : FaceOn F A) (g : FaceOn G (insert j P)) (h : FaceOn H {p,j,q,w})
    (a : F.Agree G) (b : F.Agree H) (c : G.Agree H) :
    ∃ L : Family S, F.Extends L ∧ G.Extends L ∧ H.Extends L ∧ L.dom (insert j A) := by
  let D := (F.merge G a).merge H (Family.merge_more a b c)
  let B := insert q (insert j P)
  have dom (U) : D.dom U ↔ U ⊆ A ∨ U ⊆ insert j P ∨ U ⊆ ({p,j,q,w} : Finset ℕ) := by
    change ((F.dom U ∨ G.dom U) ∨ H.dom U) ↔ _
    rw [f,g,h,or_assoc]
  have v : Pivot D B p := by
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem s.prev),?_,?_⟩
    · intro U _ u
      rw [dom] at u ⊢
      exact u.imp (Finset.insert_subset (s.old s.prev))
        (Or.imp (Finset.insert_subset (Finset.mem_insert_of_mem s.prev)) (Finset.insert_subset (by simp)))
    intro U sub out
    rw [dom] at out
    have hq := miss sub (fun t => out (.inr (.inl t)))
    obtain ⟨i,u,ne⟩ := outside (A:={p,j,q,w}) (U:=U) (fun t => out (.inr (.inr t)))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    have hi := s.left i ((Finset.mem_insert.mp
      ((Finset.mem_insert.mp (sub u)).resolve_left ne.2.2.1)).resolve_left ne.2.1)
    exact ⟨i,u,q,hq,lt_of_le_of_ne (hi.resolve_right ne.2.2.2) ne.1,s.fromLeft.trans s.toRight⟩
  obtain ⟨E,e,t,z⟩ := saturate v
  have de (U) : E.dom U ↔ U ⊆ A ∨ U ⊆ B := by
    constructor
    · intro u
      rcases z u with l|l
      · rcases (dom _).mp l with k|k|k
        · exact .inl k
        · exact .inr (k.trans (Finset.subset_insert _ _))
        refine .inr (k.trans ?_)
        simp [B,Finset.insert_subset_iff,s.prev,s.tip]
      exact .inr l
    rintro (l|l)
    · exact e.1 ((dom _).mpr (.inl l))
    exact E.down t l
  have v' : Pivot E (insert j A) q := by
    refine ⟨Finset.mem_insert_of_mem s.next,?_,?_⟩
    · intro U _ u
      rw [de] at u ⊢
      exact u.imp (Finset.insert_subset s.next) (Finset.insert_subset (Finset.mem_insert_self _ _))
    intro U sub out
    rw [de] at out
    have hj := miss sub (fun t => out (.inl t))
    obtain ⟨i,u,ne⟩ := outside (A:=B) (U:=U) (fun t => out (.inr t))
    simp only [B,Finset.mem_insert,not_or] at ne
    have hi := s.right i ((Finset.mem_insert.mp (sub u)).resolve_left ne.2.1) ne.2.2
    exact ⟨j,hj,i,u,s.toRight,lt_of_le_of_ne hi (Ne.symm ne.1)⟩
  obtain ⟨L,l,r,_⟩ := saturate v'
  have fg := (Family.merge_left (Family.merge_more a b c)).trans (e.trans l)
  exact ⟨L,(Family.merge_left a).trans fg,(Family.merge_right a).trans fg,
    (Family.merge_right (Family.merge_more a b c)).trans (e.trans l),r⟩

end GLCFoundations.ChainRect
