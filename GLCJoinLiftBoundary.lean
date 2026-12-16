import GLCJoinLiftParameter

/-! # Diagram faces, including the empty boundary and intersection of two vertices -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open SimplicialModule.Boundary
variable {d : Δ[p+1] ⟶ S} (y : ConeData ((∂Δ[p+1]).ι ≫ d) (n+1))

def leading (j : Fin (p+2)) : Facet S (n+1+(p+1)+1) where
  dom := block p (n+1)
  size := rfl
  inc := both (SimplexCategory.δ j) (𝟙 ⦋n+1⦌)
  mono := mono_both _ _
  value := y.cells.app _ (face j)

theorem leading_omits (j : Fin (p+2)) :
    (leading y j).Omits (val (front (p+1) (n+1)) j) := by
  intro x
  change val (both (SimplexCategory.δ j) (𝟙 ⦋n+1⦌)) x ≠ _
  rcases blocks (p := p) (n := n+1) x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [both_front]
    exact fun e => Fin.succAbove_ne _ _ (front_inj _ _ e)
  rw [both_back]
  exact (separated _ _).ne'

theorem leading_ordered (j k : Fin (p+2)) (e : k < j) :
    (leading y j).Meets (leading y k) := by
  cases p with
  | zero =>
    refine ⟨⦋n+1⦌,rfl,back 0 (n+1),back 0 (n+1),mono_back _ _,mono_back _ _,?_,?_⟩
    · dsimp only [leading]; rw [back_both,back_both]
    exact (congrFun (NatTrans.congr_app y.tail _) (face j)).trans
      (congrFun (NatTrans.congr_app y.tail _) (face k)).symm
  | succ p =>
    obtain ⟨s,t,hs,ht,h⟩ := separate_pair e
    have q : SimplexCategory.δ s ≫ SimplexCategory.δ j =
        SimplexCategory.δ t ≫ SimplexCategory.δ k := by
      rw [hs,ht]; exact SimplexCategory.δ_comp_δ h
    refine ⟨block p (n+1),rfl,both (SimplexCategory.δ s) (𝟙 ⦋n+1⦌),
      both (SimplexCategory.δ t) (𝟙 ⦋n+1⦌),mono_both _ _,mono_both _ _,?_,?_⟩
    · dsimp only [leading]; rw [both_comp,both_comp,q]
    have u : (∂Δ[p+2] : SSet.{u}).map (SimplexCategory.δ s).op (face j) =
        (∂Δ[p+2] : SSet.{u}).map (SimplexCategory.δ t).op (face k) := by
      apply Subtype.ext
      change (Δ[p+2] : SSet.{u}).map (SimplexCategory.δ s).op (face j).val =
        (Δ[p+2] : SSet.{u}).map (SimplexCategory.δ t).op (face k).val
      rw [face_val,face_val]
      exact congrArg SSet.stdSimplex.objEquiv.symm q
    exact (FunctorToTypes.naturality _ _ y.cells (SimplexCategory.δ s).op (face j)).symm.trans
      ((congrArg (y.cells.app _) u).trans (FunctorToTypes.naturality _ _ y.cells _ _))

theorem leading_meet (j k : Fin (p+2)) (e : j ≠ k) :
    (leading y j).Meets (leading y k) := by
  rcases lt_or_gt_of_ne e with h|h
  · exact (leading_ordered y k j h).symm
  exact leading_ordered y j k h

theorem read_face {x : ConeData d n} (j : Fin (p+2)) :
    S.map (both (SimplexCategory.δ j) (𝟙 ⦋n⦌)).op (read x) =
      x.cells.app _ (face j).val := by
  rw [face_val]
  exact (FunctorToTypes.naturality _ _ x.cells (SimplexCategory.δ j).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p+1⦌))).symm

variable {i : Fin (n+2)} (w : Horn (under d) i)
  (h : (w.map (restrict (∂Δ[p+1]).ι rfl)).Matches y)
include h in
theorem cross (j : Fin (p+2)) (k : Kept i) : (leading y j).Meets (parameter w k) := by
  refine ⟨block p n,by change n+p+1+2 = n+1+(p+1)+1; omega,
    both (𝟙 ⦋p⦌) (SimplexCategory.δ k.val),both (SimplexCategory.δ j) (𝟙 ⦋n⦌),
    mono_both _ _,mono_both _ _,?_,?_⟩
  · dsimp only [leading,parameter]
    rw [both_comp,both_comp,Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]
  dsimp only [leading,parameter]
  rw [read_face]
  exact congrFun (NatTrans.congr_app (congrArg ConeData.cells (h k)) _) (face j)

def emptyFace {d : Δ[0] ⟶ S} (z : ConeData ((∂Δ[0]).ι ≫ d) (n+1)) (_ : Idx 0) :
    Facet S (n+1+0+1) :=
  ⟨⦋n+1⦌,rfl,back 0 (n+1),mono_back _ _,z.tip⟩

theorem empty_cross {d : Δ[0] ⟶ S} (z : ConeData ((∂Δ[0]).ι ≫ d) (n+1))
    (v : Horn (under d) i) (a : (v.map (restrict (∂Δ[0]).ι rfl)).Matches z)
    (j : Idx 0) (k : Kept i) : (emptyFace z j).Meets (parameter v k) := by
  refine ⟨⦋n⦌,rfl,SimplexCategory.δ k.val,back 0 n,inferInstance,mono_back _ _,?_,?_⟩
  · dsimp only [parameter,emptyFace]; rw [back_both]
  have e := congrArg ConeData.tip (a k)
  exact e.trans (read_tip (d := d) (n := n) (v.face k)).symm

end GLCFoundations.CoherentNerve.Cocones.Lifting
