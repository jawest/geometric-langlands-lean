import GLCJoinLiftHorns

/-! # The retained parameter faces and the shifted missing index -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

variable {i : Fin (n+2)}

theorem front_inj (p n : ℕ) : Function.Injective (val (front p n)) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (n+p+1+1)) h)

theorem back_inj (p n : ℕ) : Function.Injective (val (back p n)) :=
  SimplexCategory.mono_iff_injective.mp (mono_back p n)

theorem joined [SSet.Quasicategory S] (hi : i < Fin.last (n+1))
    (a : Idx p → Facet S (n+1+p+1)) (b : Kept i → Facet S (n+1+p+1))
    (ha : ∀ j, (a j).Omits (val (front p (n+1)) j))
    (hb : ∀ k, (b k).Omits (val (back p (n+1)) k.val))
    (aa : ∀ j k, j ≠ k → (a j).Meets (a k))
    (ab : ∀ j k, (a j).Meets (b k))
    (bb : ∀ j k, j ≠ k → (b j).Meets (b k)) :
    ∃ x : S.obj (op (block p (n+1))),
      (∀ j, S.map (a j).inc.op x = (a j).value) ∧ (∀ k, S.map (b k).inc.op x = (b k).value) := by
  let f := Sum.elim a b
  let v : Idx p ⊕ Kept i → Idx (n+1+p+1) :=
    Sum.elim (val (front p (n+1))) (fun j => val (back p (n+1)) j.val)
  let z := val (back p (n+1)) i
  have hz : 0 < z := show 0 < p+1+i.val from by omega
  have hlast : z < Fin.last (n+1+p+1) := by
    change p+1+i.val < n+1+p+1
    have h : i.val < n+1 := hi
    omega
  have cover (j : Idx (n+1+p+1)) (hj : j ≠ z) : ∃ k, v k = j := by
    rcases blocks (p := p) (n := n+1) j with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact ⟨.inl j,rfl⟩
    exact ⟨.inr ⟨j,fun e => hj (congrArg (val (back p (n+1))) e)⟩,rfl⟩
  have miss (j) : v j ≠ z := by
    cases j with
    | inl j => exact (separated j i).ne
    | inr k => exact fun e => k.property (back_inj _ _ e)
  have inj : Function.Injective v := by
    rintro (j|j) (k|k) e
    · exact congrArg Sum.inl (front_inj _ _ e)
    · exact ((separated j k.val).ne e).elim
    · exact ((separated k j.val).ne e.symm).elim
    exact congrArg Sum.inr (Subtype.ext (back_inj _ _ e))
  have meet (j k) (e : j ≠ k) : (f j).Meets (f k) := by
    cases j with
    | inl j =>
      cases k with
      | inl k => exact aa j k (fun u => e (congrArg Sum.inl u))
      | inr k => exact ab j k
    | inr j =>
      cases k with
      | inl k => exact (ab k j).symm
      | inr k => exact bb j k (fun u => e (congrArg Sum.inr u))
  obtain ⟨x,hx⟩ := Facet.fill f v z hz hlast cover (Sum.rec ha hb) miss inj meet
  exact ⟨x,fun j => hx (.inl j),fun k => hx (.inr k)⟩

variable {d : Δ[p] ⟶ S} (w : Horn (under d) i)

def parameter (j : Kept i) : Facet S (n+1+p+1) where
  dom := block p n
  size := by change n+p+1+1 = n+1+p+1; omega
  inc := both (𝟙 ⦋p⦌) (SimplexCategory.δ j.val)
  mono := mono_both _ _
  value := read (d := d) (n := n) (w.face j)

theorem parameter_omits (j : Kept i) :
    (parameter w j).Omits (val (back p (n+1)) j.val) := by
  intro x
  change val (both (𝟙 ⦋p⦌) (SimplexCategory.δ j.val)) x ≠ _
  rcases blocks (p := p) (n := n) x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [both_front]; exact (separated _ _).ne
  rw [both_back]
  exact fun e => Fin.succAbove_ne _ _ (back_inj p (n+1) e)

theorem parameter_ordered (j k : Kept i) (e : k.val < j.val) :
    (parameter w j).Meets (parameter w k) := by
  cases n with
  | zero =>
    have a := k.property
    have b := j.property
    omega
  | succ n =>
    obtain ⟨s,t,hs,ht,h⟩ := separate_pair e
    have q : SimplexCategory.δ s ≫ SimplexCategory.δ j.val =
        SimplexCategory.δ t ≫ SimplexCategory.δ k.val := by
      rw [hs,ht]; exact SimplexCategory.δ_comp_δ h
    refine ⟨block p n,by change n+p+1+2 = n+1+1+p+1; omega,
      both (𝟙 ⦋p⦌) (SimplexCategory.δ s),both (𝟙 ⦋p⦌) (SimplexCategory.δ t),
      mono_both _ _,mono_both _ _,?_,?_⟩
    · dsimp only [parameter]
      rw [both_comp,both_comp,q]
    have u := congrArg (read (d := d) (n := n)) (w.compat j k _ _ q)
    change read (ConeData.pull (SimplexCategory.δ s) (d := d) (w.face j)) =
      read (ConeData.pull (SimplexCategory.δ t) (d := d) (w.face k)) at u
    rw [read_pull,read_pull] at u
    exact u

theorem parameter_meet (j k : Kept i) (e : j ≠ k) : (parameter w j).Meets (parameter w k) := by
  rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun h => e (Subtype.ext h)) with h|h
  · exact (parameter_ordered w k j h).symm
  exact parameter_ordered w j k h

end GLCFoundations.CoherentNerve.Cocones.Lifting
