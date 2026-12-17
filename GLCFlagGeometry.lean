import GLCFlagSplit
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
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

abbrev send (f : ⦋p⦌ ⟶ ⦋q⦌) (a : (Right.leg i).obj t) :=
  (Right.push (act (extend f)) (act_old f i) (act_end f)).app t a

theorem send_old (f : ⦋p⦌ ⟶ ⦋q⦌) (a : (Right.leg i).obj t) (r) (x : V.{u} q) :
    old x ∈ ((send f a).obj r).I ↔ ∃ z, old z ∈ (a.obj r).I ∧ act f z = x := by
  rw [send,push_set]
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨z,rfl⟩|rfl := casesPt v
    · rw [act_old] at e
      exact ⟨z,h,old_inj e⟩
    rw [act_end] at e
    exact (old_ne x e.symm).elim
  rintro ⟨z,h,rfl⟩
  exact ⟨_,h,act_old f z⟩

theorem splice_map (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌)
    (a : (Right.leg i).obj t) (b : (link j).obj t) :
    Sweep.sendBoth f g (splice a b) = splice (send f a) (Bridge.Cell.pushed g b) := by
  apply flags_ext
  intro r
  rw [Sweep.sendBoth,push_set]
  ext z
  constructor
  · rintro ⟨v,(⟨x,h,rfl⟩|⟨y,h,rfl⟩),rfl⟩
    · rw [moveL,spliceL,send_old]
      exact ⟨_,h,rfl⟩
    rw [moveR,spliceR,Bridge.push_mem]
    exact ⟨_,h,rfl⟩
  rintro (⟨x,h,rfl⟩|⟨y,h,rfl⟩)
  · obtain ⟨v,hv,rfl⟩ := (send_old f a r x).mp h
    exact ⟨_,(spliceL a b r v).mpr hv,moveL f g v⟩
  obtain ⟨v,hv,rfl⟩ := (Bridge.push_mem g b r y).mp h
  exact ⟨_,(spliceR a b r v).mpr hv,moveR f g v⟩

abbrev before (b : (paths i' i).obj t) :=
  ((SimplicialThickening.functor (act (initial p))).map (pt i') (pt i)).app t b
abbrev lo (n : ℕ) (b : (paths i' i).obj t) :=
  ((SimplicialThickening.functor (act (front p n))).map (pt i') (pt i)).app t b
abbrev hi (p : ℕ) (b : (paths j j').obj t) :=
  ((SimplicialThickening.functor (act (back p n))).map (pt j) (pt j')).app t b

theorem splice_pre (x : (paths i' i).obj t) (a : (Right.leg i).obj t) (b : (link j).obj t) :
    Right.join (lo n x) (splice a b) = splice (i := i') (Right.join (before x) a) b := by
  apply flags_ext
  intro r
  ext z
  change z ∈ L n '' (x.obj r).I ∪ ((splice a b).obj r).I ↔ _
  constructor
  · rintro (⟨v,h,rfl⟩|⟨v,h,rfl⟩|⟨v,h,rfl⟩)
    · exact .inl ⟨v,.inl ⟨v,h,rfl⟩,rfl⟩
    · exact .inl ⟨v,.inr h,rfl⟩
    exact .inr ⟨v,h,rfl⟩
  rintro (⟨v,(⟨w,h,e⟩|h),rfl⟩|⟨v,h,rfl⟩)
  · obtain rfl := old_inj (show old w = old v from e)
    exact .inl ⟨_,h,rfl⟩
  · exact .inr (.inl ⟨_,h,rfl⟩)
  exact .inr (.inr ⟨_,h,rfl⟩)

theorem splice_post (a : (Right.leg i).obj t) (b : (link j).obj t) (x : (paths j j').obj t) :
    Right.join (splice a b) (hi p x) = splice (j := j') a (Right.join b (upPath x)) := by
  apply flags_ext
  intro r
  ext z
  change z ∈ ((splice a b).obj r).I ∪ R p '' (x.obj r).I ↔ _
  constructor
  · rintro ((⟨v,h,rfl⟩|⟨v,h,rfl⟩)|⟨v,h,rfl⟩)
    · exact .inl ⟨_,h,rfl⟩
    · exact .inr ⟨_,.inl h,rfl⟩
    exact .inr ⟨v,.inr ⟨v,h,rfl⟩,rfl⟩
  rintro (⟨v,h,rfl⟩|⟨v,(h|h),rfl⟩)
  · exact .inl (.inl ⟨_,h,rfl⟩)
  · exact .inl (.inr ⟨_,h,rfl⟩)
  exact .inr ⟨_,(Bridge.high_mem x r v).mp h,rfl⟩

end GLCFoundations.Spaces.Subsets
