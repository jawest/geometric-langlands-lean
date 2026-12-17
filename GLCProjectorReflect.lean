import GLCProjectorPost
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

theorem lift_cone (hp : Emb p) (y : ConeData (d ≫ p) n) {x : S _⦋n⦌} (r : p.app _ x = y.tip) :
    ∃ z : ConeData d n, z.tip = x ∧ postCone p z = y := by
  have h (t) (a : K.obj t) :
      ∃ b : S.obj (op (block t.unop.len n)), p.app _ b = y.cells.app t a :=
    cell_lift (m := t.unop.len) hp y r a
  choose c hc using h
  let cells : K ⟶ Cocones.mixed S n := {
    app := c
    naturality := by
      intro i j θ
      funext a
      apply hp.inj (n := n+j.unop.len+1)
      exact (hc _ _).trans ((congrFun (y.cells.naturality θ) a).trans
        ((congrArg ((Cocones.mixed T n).map θ) (hc i a).symm).trans
          (FunctorToTypes.naturality _ _ p (both (Right.arr θ.unop) (𝟙 ⦋n⦌)).op _).symm)) }
  have base : cells ≫ Cocones.diagram S n = d := by
    apply NatTrans.ext
    funext t a
    apply hp.inj (n := t.unop.len)
    exact (FunctorToTypes.naturality _ _ p (front t.unop.len n).op (c t a)).trans
      ((congrArg (T.map (front t.unop.len n).op) (hc t a)).trans
        (congrFun (NatTrans.congr_app y.base t) a))
  have tail : cells ≫ apex S n = fixed K x := by
    apply NatTrans.ext
    funext t a
    apply hp.inj
    exact (FunctorToTypes.naturality _ _ p (Cocones.back t.unop.len n).op (c t a)).trans
      ((congrArg (T.map (Cocones.back t.unop.len n).op) (hc t a)).trans
        ((congrFun (NatTrans.congr_app y.tail t) a).trans r.symm))
  exact ⟨⟨x,cells,base,tail⟩,rfl,ConeData.ext r (NatTrans.ext (funext (fun t => funext (hc t))))⟩

/-- Full embeddings induce full embeddings on join-defined cocones
for arbitrary shapes. Only vertices of the apex simplex need lifting. -/
theorem post_emb (hp : Emb p) (d : K ⟶ S) : Emb (post p d) where
  inj h := post_inj hp h
  lift {n} z h := by
    obtain ⟨x,r⟩ := hp.lift z.tip (by
      intro i
      obtain ⟨a,u⟩ := h i
      exact ⟨a.tip,congrArg ConeData.tip u⟩)
    obtain ⟨y,_,e⟩ := lift_cone hp z r
    exact ⟨y,e⟩

theorem reflect (hp : Emb p) (y : ConeData (d ≫ p) 0) {x : S _⦋0⦌}
    (r : p.app _ x = y.tip) (h : IsColimitVertex (d ≫ p) y) :
    ∃ z : ConeData d 0, IsColimitVertex d z ∧ z.tip = x ∧ postCone p z = y := by
  obtain ⟨z,t,u⟩ := lift_cone hp y r
  subst y
  exact ⟨z,(post_emb hp d).initial z h,t,rfl⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
