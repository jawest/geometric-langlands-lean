import GLCCoconeSpace

/-! # Gluing cocones on pushouts of indexing simplicial sets -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

variable {B P : SSet.{u}} {a : B ⟶ K} {b : B ⟶ L} {i : K ⟶ P} {j : L ⟶ P}
  (sq : IsPushout a b i j) (d : P ⟶ S)

include sq in
theorem boundary_eq : b ≫ j ≫ d = a ≫ i ≫ d := by
  rw [← Category.assoc,← Category.assoc,sq.w]

include sq in
theorem restrictions :
    restrict i (d := d) rfl ≫ restrict a rfl =
      restrict j (d := d) rfl ≫ restrict b (boundary_eq sq d) := by
  apply NatTrans.ext
  funext t x
  apply ConeData.ext
  · rfl
  change a ≫ i ≫ x.cells = b ≫ j ≫ x.cells
  rw [← Category.assoc,← Category.assoc,sq.w]

variable {d}

def glue (x : ConeData (i ≫ d) n) (y : ConeData (j ≫ d) n)
    (e : (restrict a rfl).app (op ⦋n⦌) x =
      (restrict b (boundary_eq sq d)).app (op ⦋n⦌) y) : ConeData d n where
  tip := x.tip
  cells := sq.desc x.cells y.cells (congrArg ConeData.cells e)
  base := by
    apply sq.hom_ext
    · rw [← Category.assoc,sq.inl_desc,x.base]
    rw [← Category.assoc,sq.inr_desc,y.base]
  tail := by
    have he : x.tip = y.tip := congrArg ConeData.tip e
    apply sq.hom_ext
    · rw [← Category.assoc,sq.inl_desc,x.tail]; rfl
    rw [← Category.assoc,sq.inr_desc,y.tail,he]; rfl

variable (c : PullbackCone (restrict a (d := i ≫ d) rfl) (restrict b (boundary_eq sq d)))

def descend : c.pt ⟶ under d where
  app t z := glue sq (n := t.unop.len) (c.fst.app _ z) (c.snd.app _ z)
    (congrFun (NatTrans.congr_app c.condition t) z)
  naturality t r θ := by
    funext z
    dsimp only [types_comp_apply]
    have hl := FunctorToTypes.naturality _ _ c.fst θ z
    have hr := FunctorToTypes.naturality _ _ c.snd θ z
    apply ConeData.ext
    · have e := congrArg ConeData.tip hl
      exact e
    dsimp only [glue,under,ConeData.pull]
    apply sq.hom_ext
    · rw [sq.inl_desc,sq.inl_desc_assoc]
      exact congrArg ConeData.cells hl
    rw [sq.inr_desc,sq.inr_desc_assoc]
    exact congrArg ConeData.cells hr

theorem descend_left : descend sq c ≫ restrict i rfl = c.fst := by
  apply NatTrans.ext
  funext t z
  apply ConeData.ext
  · rfl
  exact sq.inl_desc _ _ _

theorem descend_right : descend sq c ≫ restrict j rfl = c.snd := by
  apply NatTrans.ext
  funext t z
  apply ConeData.ext
  · have e := congrArg ConeData.tip (congrFun (NatTrans.congr_app c.condition t) z)
    exact e
  exact sq.inr_desc _ _ _

theorem descend_unique (m : c.pt ⟶ under d) (l : m ≫ restrict i rfl = c.fst)
    (r : m ≫ restrict j rfl = c.snd) : m = descend sq c := by
  apply NatTrans.ext
  funext t z
  have e := congrFun (NatTrans.congr_app l t) z
  apply ConeData.ext
  · have w := congrArg ConeData.tip e
    exact w
  apply sq.hom_ext
  · exact (congrArg ConeData.cells e).trans (sq.inl_desc _ _ _).symm
  exact (congrArg ConeData.cells (congrFun (NatTrans.congr_app r t) z)).trans
    (sq.inr_desc _ _ _).symm

variable (d)

/-- Contravariant descent in all parameter degrees. Both restrictions
preserve the varying apex even when B is empty. -/
theorem pullback :
    IsPullback (restrict i (d := d) rfl) (restrict j (d := d) rfl)
      (restrict a rfl) (restrict b (boundary_eq sq d)) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (restrictions sq d)
    (descend sq) (descend_left sq) (descend_right sq) (descend_unique sq))

theorem attach (m : ℕ) {f : (∂Δ[m] : SSet.{u}) ⟶ K} {s : Δ[m] ⟶ P}
    (h : IsPushout f (∂Δ[m]).ι i s) :
    IsPullback (restrict i (d := d) rfl) (restrict s (d := d) rfl)
      (restrict f rfl) (restrict (∂Δ[m]).ι (boundary_eq h d)) :=
  pullback h d

end GLCFoundations.CoherentNerve.Cocones
