import GLCOrdJoin

/-! The boundary faces of the parameter block. In dimension one
their overlap is the common diagram simplex. -/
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

def front_mono (p q : ℕ) : Mono (front p q) :=
  SimplexCategory.mono_iff_injective.mpr (front_inj p q)

def emptyFace (x : S _⦋n+2⦌) (_ : Idx 0) : Facet S (0+(n+2)+1) :=
  ⟨⦋n+2⦌,by simp,front _ _,front_mono _ _,x⟩

/-- At parameter dimension zero the entire prescribed back boundary
is just the indexing simplex itself. -/
def vertexConditions [SSet.Quasicategory S] (d : K ⟶ S) : Conditions K S 0 where
  fits := fun {t} x y => (Cocones.diagram S 0).app t y = d.app t x
  stable := by
    intro r s φ x y h
    rw [FunctorToTypes.naturality,FunctorToTypes.naturality,h]
  fill := by
    intro n i hi w x h
    let u := d.app _ x
    have cross (j : Kept i) (k : Idx 0) : (leftFace w j).Meets (emptyFace u k) := by
      refine ⟨⦋n+1⦌,by simp,front (n+1) 0,SimplexCategory.δ j.val,
        front_mono _ _,inferInstance,?_,?_⟩
      · exact front_both _ _
      exact (h j).trans (FunctorToTypes.naturality _ _ d (SimplexCategory.δ j.val).op x)
    obtain ⟨z,hz,e⟩ := joinedFront hi (leftFace w) (emptyFace u)
      (left_omits w) (fun k l => (separated l k).ne) (left_meet w)
      cross (fun a b e => (e (Subsingleton.elim (α := Fin 1) _ _)).elim)
    exact ⟨z,hz,e 0⟩

variable (w : Shell (Cocones.under d) m) (x : K _⦋n+2⦌)

def rightFace (k : Idx (m+1)) : Facet S (m+1+(n+2)+1) where
  dom := block (n+2) m
  size := by change m+(n+2)+1+1 = m+1+(n+2)+1; omega
  inc := both (𝟙 ⦋n+2⦌) (SimplexCategory.δ k)
  mono := mono_both _ _
  value := (w.face k).cells.app _ x

theorem right_omits (k : Idx (m+1)) :
    (rightFace w x k).Omits (val (back (n+2) (m+1)) k) := by
  intro a
  change val (both (𝟙 ⦋n+2⦌) (SimplexCategory.δ k)) a ≠ _
  rcases blocks (p := n+2) (n := m) a with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [both_front];exact (separated _ _).ne
  rw [both_back]
  exact fun e => Fin.succAbove_ne _ _ (back_inj _ _ e)

theorem right_ordered (j k : Idx (m+1)) (e : k < j) :
    (rightFace w x j).Meets (rightFace w x k) := by
  cases m with
  | zero =>
    refine ⟨⦋n+2⦌,by simp;omega,front (n+2) 0,front (n+2) 0,front_mono _ _,front_mono _ _,?_,?_⟩
    · dsimp only [rightFace];rw [front_both,front_both]
    exact (congrFun (NatTrans.congr_app (w.face j).base _) x).trans
      (congrFun (NatTrans.congr_app (w.face k).base _) x).symm
  | succ m =>
    obtain ⟨a,b,ha,hb,h⟩ := separate_pair e
    have q : SimplexCategory.δ a ≫ SimplexCategory.δ j =
        SimplexCategory.δ b ≫ SimplexCategory.δ k := by
      rw [ha,hb]; exact SimplexCategory.δ_comp_δ h
    refine ⟨block (n+2) m,by change m+(n+2)+1+2 = m+1+1+(n+2)+1;omega,
      both (𝟙 ⦋n+2⦌) (SimplexCategory.δ a),both (𝟙 ⦋n+2⦌) (SimplexCategory.δ b),
      mono_both _ _,mono_both _ _,?_,?_⟩
    · dsimp only [rightFace];rw [both_comp,both_comp,q]
    subst j k
    exact congrFun (NatTrans.congr_app (congrArg ConeData.cells (w.compat a b h)) _) x

theorem right_meet (j k : Idx (m+1)) (e : j ≠ k) :
    (rightFace w x j).Meets (rightFace w x k) := by
  rcases lt_or_gt_of_ne e with h|h
  · exact (right_ordered w x k j h).symm
  exact right_ordered w x j k h


def shellConditions [SSet.Quasicategory S] : Conditions K S (m+1) where
  fits := fun {t} x z => ∀ j, (reindex S (SimplexCategory.δ j)).app t z = (w.face j).cells.app t x
  stable := by
    intro r s φ x y h j
    rw [FunctorToTypes.naturality,FunctorToTypes.naturality,h]
    rfl
  fill := by
    intro n i hi v x h
    have cross (j : Kept i) (k : Idx (m+1)) :
        (leftFace v j).Meets (rightFace w x k) := by
      refine ⟨block (n+1) m,by change m+(n+1)+1+2 = m+1+(n+2)+1;omega,
        both (𝟙 ⦋n+1⦌) (SimplexCategory.δ k),both (SimplexCategory.δ j.val) (𝟙 ⦋m⦌),
        mono_both _ _,mono_both _ _,?_,?_⟩
      · dsimp only [leftFace,rightFace]
        rw [both_comp,both_comp,Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]
      exact (h j k).trans (FunctorToTypes.naturality _ _ (w.face k).cells
        (SimplexCategory.δ j.val).op x)
    obtain ⟨z,hz,e⟩ := joinedFront hi (leftFace v) (rightFace w x)
      (left_omits v) (right_omits w x) (left_meet v) cross (right_meet w x)
    exact ⟨z,hz,e⟩
end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
