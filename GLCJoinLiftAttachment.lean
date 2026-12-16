import GLCJoinLiftRight

/-! # Fibration comparisons on attached cocone spaces -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open scoped SSet.modelCategoryQuillen
open HomotopicalAlgebra

theorem base_change {B P : SSet.{u}} {i : P ⟶ K} {j : P ⟶ L}
    {a : K ⟶ B} {b : L ⟶ B} (q : IsPullback i j a b) (h : BeforeLast b) :
    BeforeLast i := by
  intro n k hk w y e
  have g : ((w.map j).map b).Matches (a.app _ y) := by
    intro u
    change B.map (SimplexCategory.δ u.val).op (a.app _ y) = b.app _ (j.app _ (w.face u))
    rw [← FunctorToTypes.naturality]
    exact (congrArg (a.app _) (e u)).trans (congrFun (NatTrans.congr_app q.w _) (w.face u))
  obtain ⟨z,t,s⟩ := h hk _ _ g
  obtain ⟨r,r₁,r₂⟩ := Maps.assemble q y z s.symm
  refine ⟨r,fun u => ?_,r₁⟩
  apply Maps.ext q
  · change i.app _ (P.map _ _) = _
    rw [FunctorToTypes.naturality,r₁]
    exact e u
  change j.app _ (P.map _ _) = _
  rw [FunctorToTypes.naturality,r₂]
  exact t u

theorem rim_fibration [SSet.Quasicategory S] (d : Δ[p] ⟶ S)
    (x y : (under d) _⦋0⦌) : Fibration (Maps.act (rim d) x y) :=
  BeforeLast.kan (before_last d) x y

theorem along_boundary [SSet.Quasicategory S] (d : Δ[p] ⟶ S)
    {b : (∂Δ[p] : SSet.{u}) ⟶ S} (e : (∂Δ[p]).ι ≫ d = b) :
    BeforeLast (restrict _ e) := by
  subst b
  exact before_last d

variable {P : SSet.{u}} {f : (∂Δ[m] : SSet.{u}) ⟶ K}
    {i : K ⟶ P} {s : Δ[m] ⟶ P} (h : IsPushout f (∂Δ[m]).ι i s) (d : P ⟶ S)

include h in
theorem attachment [SSet.Quasicategory S] : BeforeLast (restrict i (d := d) rfl) :=
  base_change (attach d m h) (along_boundary (s ≫ d) (boundary_eq h d))

include h in
theorem attachment_quasi [SSet.Quasicategory S] [SSet.Quasicategory (under (i ≫ d))] :
    SSet.Quasicategory (under d) :=
  BeforeLast.source (attachment h d)

include h in
theorem attachment_fibration [SSet.Quasicategory S] (x y : (under d) _⦋0⦌) :
    Fibration (Maps.act (restrict i (d := d) rfl) x y) :=
  BeforeLast.kan (attachment h d) x y

/-- The right mapping pullback is along a Kan fibration. The apexes of
the two restricted simplices are compared using the actual pushout equality. -/
theorem mapping_square [SSet.Quasicategory S] (x y : (under d) _⦋0⦌) :
    let l := restrict i (d := d) rfl
    let r := restrict s (d := d) rfl
    let b := Maps.other (attach d m h) x y
    IsPullback (Maps.act l x y) (Maps.act r x y)
      (Maps.act (restrict f rfl) (l.app _ x) (l.app _ y)) b ∧
      Fibration b ∧ Fibration (Maps.act l x y) := by
  refine ⟨attach_maps d h x y,?_,attachment_fibration h d x y⟩
  have aux {U V : SSet.{u}} {p : U ⟶ V} {x y : U _⦋0⦌} {x' y' : V _⦋0⦌}
      (e : p.app _ x = x') (g : p.app _ y = y') (hp : BeforeLast p) :
      Fibration (Reflection.onRight p e g) := by
    subst x' y'
    exact BeforeLast.kan hp _ _
  exact aux _ _ (along_boundary (s ≫ d) (boundary_eq h d))

end GLCFoundations.CoherentNerve.Cocones.Lifting
