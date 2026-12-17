import GLCProjectorSupplied
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}
open PerfectNerve (Emb atV point_map point_nat)
variable {S T K : SSet.{u}} {p : S ⟶ T} {d : K ⟶ S} {n m : ℕ}

/-- Postcompose both parts of the join. -/
def postCone (p : S ⟶ T) (x : ConeData d n) : ConeData (d ≫ p) n where
  tip := p.app _ x.tip
  cells := {
    app t a := p.app _ (x.cells.app t a)
    naturality := by
      intro i j θ
      funext a
      exact (congrArg (p.app _) (congrFun (x.cells.naturality θ) a)).trans
        (FunctorToTypes.naturality _ _ p (both (Right.arr θ.unop) (𝟙 ⦋n⦌)).op _) }
  base := by
    apply NatTrans.ext
    funext t a
    exact (FunctorToTypes.naturality _ _ p (front t.unop.len n).op
      (x.cells.app _ a)).symm.trans (congrArg (p.app _) (congrFun (NatTrans.congr_app x.base t) a))
  tail := by
    apply NatTrans.ext
    funext t a
    exact (FunctorToTypes.naturality _ _ p (Cocones.back t.unop.len n).op
      (x.cells.app _ a)).symm.trans (congrArg (p.app _) (congrFun (NatTrans.congr_app x.tail t) a))

def post (p : S ⟶ T) (d : K ⟶ S) : under d ⟶ under (d ≫ p) where
  app _ := postCone p
  naturality := by
    intro i j θ
    funext x
    apply ConeData.ext
    · exact FunctorToTypes.naturality _ _ p θ x.tip
    apply NatTrans.ext
    funext t a
    exact FunctorToTypes.naturality _ _ p (both (𝟙 ⦋t.unop.len⦌) (Right.arr θ.unop)).op
      (x.cells.app _ a)

theorem post_inj (hp : Emb p) {x y : ConeData d n}
    (h : postCone p x = postCone p y) : x = y := by
  apply ConeData.ext
  · exact hp.inj (congrArg ConeData.tip h)
  apply NatTrans.ext
  funext t a
  exact hp.inj (n := n+t.unop.len+1) (congrFun (NatTrans.congr_app (congrArg ConeData.cells h) t) a)

theorem cell_lift (hp : Emb p) (y : ConeData (d ≫ p) n) {x : S _⦋n⦌} (r : p.app _ x = y.tip)
    (a : K _⦋m⦌) : ∃ b : S.obj (op (block m n)), p.app _ b = y.cells.app (op ⦋m⦌) a := by
  apply hp.lift (n := n+m+1)
  intro i
  rcases blocks (p := m) (n := n) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · have e : T.map (front m n).op (y.cells.app (op ⦋m⦌) a) = p.app _ (d.app _ a) :=
      congrFun (NatTrans.congr_app y.base _) a
    rw [← point_map (X := T) (n := n+m+1) _ (front m n) i,e,point_nat]
    exact ⟨_,rfl⟩
  have e : T.map (Cocones.back m n).op (y.cells.app (op ⦋m⦌) a) = y.tip :=
    congrFun (NatTrans.congr_app y.tail _) a
  rw [← point_map (X := T) (n := n+m+1) _ (Cocones.back m n) i,e,← r,point_nat]
  exact ⟨_,rfl⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
