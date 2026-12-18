import GLCEnvelopeJoin
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open FieldStages.Weights.Telescope.Ordinal
open SimplicialModule.Boundary
variable {n m : ℕ} {S K L E : SSet.{u}} {d : K ⟶ S}
open CoherentNerve.Span (reverse turn turn_turn turn_comp clock)
open Reflection (turn_face reverse_face)
open EndpointPath (I)
variable {i : Fin (n+2)}

def Starts (R : Conditions K S m) : Prop :=
  ∀ {i : Fin 2}, 0 < i → ∀ (w : Horn (mixed S m) i) (x : K _⦋1⦌),
    (∀ j : Kept i, R.fits (K.δ j.val x) (w.face j)) → ∃ z, w.Matches z ∧ R.fits x z

def emptyFace (x : S _⦋n+1⦌) (_ : Idx 0) : Facet S (0+(n+1)+1) :=
  ⟨⦋n+1⦌,by simp,front _ _,front_mono _ _,x⟩

/-- At parameter dimension zero the entire prescribed back boundary
is just the indexing simplex itself. -/
theorem vertexEdge [SSet.Quasicategory S] (d : K ⟶ S) : Starts (vertexConditions d) := by
    intro i hi w x h

    simp only [vertexConditions] at h ⊢
    let u := d.app _ x
    have cross (j : Kept i) (k : Idx 0) : (Envelope.leftFace w j).Meets (emptyFace u k) := by
      refine ⟨⦋0⦌,by simp,front 0 0,SimplexCategory.δ j.val,
        front_mono _ _,inferInstance,?_,?_⟩
      · exact front_both _ _
      exact (h j).trans (FunctorToTypes.naturality _ _ d (SimplexCategory.δ j.val).op x)
    obtain ⟨z,hz,e⟩ := Envelope.joinedFront hi (Envelope.leftFace w) (emptyFace u)
      (Envelope.left_omits w) (fun k l => (separated l k).ne) (Envelope.left_meet w)
      cross (fun a b e => (e (Subsingleton.elim (α := Fin 1) _ _)).elim)
    exact ⟨z,hz,e 0⟩

variable (w : Shell (Cocones.under d) m) (x : K _⦋n+1⦌)

def rightFace (k : Idx (m+1)) : Facet S (m+1+(n+1)+1) where
  dom := block (n+1) m
  size := by change m+(n+1)+1+1 = m+1+(n+1)+1; omega
  inc := both (𝟙 ⦋n+1⦌) (SimplexCategory.δ k)
  mono := mono_both _ _
  value := (w.face k).cells.app _ x

theorem right_omits (k : Idx (m+1)) :
    (rightFace w x k).Omits (val (back (n+1) (m+1)) k) := by
  intro a
  change val (both (𝟙 ⦋n+1⦌) (SimplexCategory.δ k)) a ≠ _
  rcases blocks (p := n+1) (n := m) a with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [both_front];exact (separated _ _).ne
  rw [both_back]
  exact fun e => Fin.succAbove_ne _ _ (back_inj _ _ e)

theorem right_ordered (j k : Idx (m+1)) (e : k < j) :
    (rightFace w x j).Meets (rightFace w x k) := by
  cases m with
  | zero =>
    refine ⟨⦋n+1⦌,by simp;omega,front (n+1) 0,front (n+1) 0,front_mono _ _,front_mono _ _,?_,?_⟩
    · dsimp only [rightFace];rw [front_both,front_both]
    exact (congrFun (NatTrans.congr_app (w.face j).base _) x).trans
      (congrFun (NatTrans.congr_app (w.face k).base _) x).symm
  | succ m =>
    obtain ⟨a,b,ha,hb,h⟩ := separate_pair e
    have q : SimplexCategory.δ a ≫ SimplexCategory.δ j =
        SimplexCategory.δ b ≫ SimplexCategory.δ k := by
      rw [ha,hb]; exact SimplexCategory.δ_comp_δ h
    refine ⟨block (n+1) m,by change m+(n+1)+1+2 = m+1+1+(n+1)+1;omega,
      both (𝟙 ⦋n+1⦌) (SimplexCategory.δ a),both (𝟙 ⦋n+1⦌) (SimplexCategory.δ b),
      mono_both _ _,mono_both _ _,?_,?_⟩
    · dsimp only [rightFace];rw [both_comp,both_comp,q]
    subst j k
    exact congrFun (NatTrans.congr_app (congrArg ConeData.cells (w.compat a b h)) _) x

theorem right_meet (j k : Idx (m+1)) (e : j ≠ k) :
    (rightFace w x j).Meets (rightFace w x k) := by
  rcases lt_or_gt_of_ne e with h|h
  · exact (right_ordered w x k j h).symm
  exact right_ordered w x j k h


theorem shellEdge [SSet.Quasicategory S] : Starts (shellConditions w) := by
    intro i hi v x h

    simp only [shellConditions] at h ⊢
    have cross (j : Kept i) (k : Idx (m+1)) :
        (Envelope.leftFace v j).Meets (rightFace w x k) := by
      refine ⟨block 0 m,by change m+0+1+2 = m+1+(0+1)+1;omega,
        both (p := 0) (q := 0) (n := m) (m := m+1) (𝟙 ⦋0⦌) (SimplexCategory.δ k),
        both (p := 0) (q := 1) (n := m) (m := m) (SimplexCategory.δ j.val) (𝟙 ⦋m⦌),
        mono_both _ _,mono_both _ _,?_,?_⟩
      · dsimp only [Envelope.leftFace,rightFace]
        rw [both_comp,both_comp,Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]
      exact (h j k).trans (FunctorToTypes.naturality _ _ (w.face k).cells
        (SimplexCategory.δ j.val).op x)
    obtain ⟨z,hz,e⟩ := Envelope.joinedFront hi (Envelope.leftFace v) (rightFace w x)
      (Envelope.left_omits v) (right_omits w x) (Envelope.left_meet v) cross (right_meet w x)
    exact ⟨z,hz,e⟩
end GLCFoundations.FiniteSubcomplex.Envelope
