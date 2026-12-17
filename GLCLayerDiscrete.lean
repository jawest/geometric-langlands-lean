import GLCLayerDecompose
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (v : J → S _⦋0⦌)

def points : const (ULift.{u+1} J) ⟶ S where
  app t j := S.map (down t.unop.len).op (v j.down)
  naturality r t φ := by
    funext j
    change _ = S.map φ (S.map _ _)
    rw [← FunctorToTypes.map_comp_apply]
    rfl

abbrev projections (j : J) := Cylinder.out (v j)

theorem front_index (n : ℕ) : front 0 n = SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0 := by
  ext i : 3
  fin_cases i
  rfl

def readPoint (x : ConeData (points v) n) (j : J) : Slice (v j) _⦋n⦌ :=
  ⟨x.cells.app (op ⦋0⦌) (ULift.up j),by
    change S.map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ 0).op _ = v j
    rw [← front_index]
    refine (congrFun (NatTrans.congr_app x.base _) (ULift.up j)).trans ?_
    change S.map (down 0).op _ = _
    rw [show down 0 = 𝟙 _ from by ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]⟩

def separate : under (points v) ⟶ bundle (projections v) where
  app t x := ⟨x.tip,readPoint v x,fun j => by
    change S.map (SimplexCategory.δ 0).op (x.cells.app (op ⦋0⦌) (ULift.up j)) = _
    rw [← FieldStages.Weights.Sums.tail_index]
    exact congrFun (NatTrans.congr_app x.tail _) (ULift.up j)⟩
  naturality r t φ := by
    funext z
    refine Common.ext rfl (funext fun j => Subtype.ext ?_)
    change S.map (both (𝟙 ⦋0⦌) (Right.arr φ.unop)).op _ = _
    rw [both_zero]
    rfl

def combine (x : Common (projections v) t) : ConeData (points v) t.unop.len where
  tip := x.tip
  cells := {
    app r j := (mixed S _).map (down r.unop.len).op (x.part j.down).val
    naturality r s φ := by
      funext j
      change _ = (mixed S _).map φ ((mixed S _).map _ _)
      rw [← FunctorToTypes.map_comp_apply]
      rfl }
  base := by
    apply NatTrans.ext
    funext r j
    refine (congrFun ((diagram S t.unop.len).naturality (down r.unop.len).op)
      (x.part j.down).val).trans ?_
    apply congrArg (S.map (down r.unop.len).op)
    change S.map (front 0 t.unop.len).op _ = _
    rw [front_index]
    exact (x.part j.down).property
  tail := by
    apply NatTrans.ext
    funext r j
    refine (congrFun ((apex S t.unop.len).naturality (down r.unop.len).op)
      (x.part j.down).val).trans ?_
    change S.map (back 0 t.unop.len).op _ = x.tip
    rw [FieldStages.Weights.Sums.tail_index]
    exact x.same j.down

theorem separate_combine (x : Common (projections v) t) :
    (separate v).app t (combine v x) = x := by
  refine Common.ext rfl (funext fun j => Subtype.ext ?_)
  change (mixed S t.unop.len).map (down 0).op (x.part j).val = _
  rw [show down 0 = 𝟙 _ from by ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _,
    op_id,FunctorToTypes.map_id_apply]

theorem combine_separate (x : (under (points v)).obj t) :
    combine v ((separate v).app t x) = x := by
  refine ConeData.ext rfl ?_
  apply NatTrans.ext
  funext r j
  exact (congrFun (x.cells.naturality (down r.unop.len).op) j).symm

def pointIso : under (points v) ≅ bundle (projections v) :=
  NatIso.ofComponents (fun _ =>
    (Equiv.toIso (show _ ≃ _ from ⟨(separate v).app _,combine v,
      combine_separate v,separate_combine v⟩))) (fun φ => (separate v).naturality φ)

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
