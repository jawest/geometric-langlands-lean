import GLCOrdNative
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}

/-- A horn on the first block and the entire boundary of the second
block omit exactly one internal face of the mixed simplex. -/
theorem joinedFront [SSet.Quasicategory S] (hi : 0 < i)
    (a : Kept i → Facet S (m+(n+2)+1)) (b : Idx m → Facet S (m+(n+2)+1))
    (ha : ∀ j, (a j).Omits (val (front (n+2) m) j.val))
    (hb : ∀ k, (b k).Omits (val (back (n+2) m) k))
    (aa : ∀ j k, j ≠ k → (a j).Meets (a k))
    (ab : ∀ j k, (a j).Meets (b k))
    (bb : ∀ j k, j ≠ k → (b j).Meets (b k)) :
    ∃ x : S.obj (op (block (n+2) m)),
      (∀ j, S.map (a j).inc.op x = (a j).value) ∧ (∀ k, S.map (b k).inc.op x = (b k).value) := by
  let f := Sum.elim a b
  let v : Kept i ⊕ Idx m → Idx (m+(n+2)+1) :=
    Sum.elim (fun j => val (front (n+2) m) j.val) (val (back (n+2) m))
  let z := val (front (n+2) m) i
  have hz : 0 < z := hi
  have hlast : z < Fin.last (m+(n+2)+1) := by
    change i.val < m+(n+2)+1
    omega
  have cover (j : Idx (m+(n+2)+1)) (hj : j ≠ z) : ∃ k, v k = j := by
    rcases blocks (p := n+2) (n := m) j with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact ⟨.inl ⟨j,fun e => hj (congrArg (val (front (n+2) m)) e)⟩,rfl⟩
    exact ⟨.inr j,rfl⟩
  have miss (j) : v j ≠ z := by
    cases j with
    | inl k => exact fun e => k.property (front_inj _ _ e)
    | inr j => exact (separated i j).ne'
  have inj : Function.Injective v := by
    rintro (j|j) (k|k) e
    · exact congrArg Sum.inl (Subtype.ext (front_inj _ _ e))
    · exact ((separated j.val k).ne e).elim
    · exact ((separated k.val j).ne e.symm).elim
    exact congrArg Sum.inr (back_inj _ _ e)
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

variable (w : Horn (mixed S m) i)
def leftFace (j : Kept i) : Facet S (m+(n+2)+1) where
  dom := block (n+1) m
  size := rfl
  inc := both (SimplexCategory.δ j.val) (𝟙 ⦋m⦌)
  mono := mono_both _ _
  value := w.face j

theorem left_omits (j : Kept i) :
    (leftFace w j).Omits (val (front (n+2) m) j.val) := by
  intro x
  change val (both (SimplexCategory.δ j.val) (𝟙 ⦋m⦌)) x ≠ _
  rcases blocks (p := n+1) (n := m) x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [both_front]
    exact fun e => Fin.succAbove_ne _ _ (front_inj _ _ e)
  rw [both_back]
  exact (separated _ _).ne'

theorem left_ordered (j k : Kept i) (e : k.val < j.val) :
    (leftFace w j).Meets (leftFace w k) := by
  obtain ⟨s,t,hs,ht,h⟩ := separate_pair e
  have q : SimplexCategory.δ s ≫ SimplexCategory.δ j.val =
      SimplexCategory.δ t ≫ SimplexCategory.δ k.val := by
    rw [hs,ht]; exact SimplexCategory.δ_comp_δ h
  refine ⟨block n m,rfl,both (SimplexCategory.δ s) (𝟙 ⦋m⦌),
    both (SimplexCategory.δ t) (𝟙 ⦋m⦌),mono_both _ _,mono_both _ _,?_,?_⟩
  · dsimp only [leftFace]; rw [both_comp,both_comp,q]
  exact w.compat j k _ _ q

theorem left_meet (j k : Kept i) (e : j ≠ k) :
    (leftFace w j).Meets (leftFace w k) := by
  rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun h => e (Subtype.ext h)) with h|h
  · exact (left_ordered w k j h).symm
  exact left_ordered w j k h

/-- Equations imposed by an already filled parameter boundary. -/
structure Conditions (K S : SSet.{u}) (m : ℕ) where
  fits : ∀ {t}, K.obj t → (mixed S m).obj t → Prop
  stable : ∀ {t s} (φ : t ⟶ s) x y, fits x y → fits (K.map φ x) ((mixed S m).map φ y)
  fill : ∀ {n} {i : Fin (n+3)}, 0 < i → ∀ (w : Horn (mixed S m) i) (x : K _⦋n+2⦌),
    (∀ j : Kept i, fits (K.δ j.val x) (w.face j)) → ∃ z, w.Matches z ∧ fits x z

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
