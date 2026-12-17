import GLCWeightNatural
/-! # Comparison to the Bousfield–Kan end

For each label pair the flag of supersets with the variable parameter
simplex before integrating. No choice of a preferred finite stage occurs.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}

def weighted (c : (fiber T X).obj t) (j : vectors X) :
    BK.flag X j ⊗ BK.param t ⟶ BK.coord T X j where
  app r p := oriented T X (n := r.unop.len) ((fiber T X).map p.2.down.op c) j p.1
  naturality := by
    intro s r θ
    funext p
    change oriented T X (n := r.unop.len) ((fiber T X).map (θ.unop ≫ p.2.down).op c) j
      ((BK.flag X j).map θ p.1) = _
    rw [op_comp,FunctorToTypes.map_comp_apply]
    exact oriented_map T X (n := s.unop.len) ((fiber T X).map p.2.down.op c) j p.1 (arr θ.unop)

def toEnd (c : (fiber T X).obj t) : (BK.total T X).obj t :=
  BK.pack T X (P := BK.domain (BK.Idx X) t) (weighted T X c)

theorem get_toEnd (c : (fiber T X).obj t) (j : vectors X) :
    BK.get T X (toEnd T X c) j = weighted T X c j :=
  BK.read_pack T X (P := BK.domain (BK.Idx X) t) _ j

theorem sample_toEnd (c : (fiber T X).obj t) (j : vectors X) (a : (BK.flag X j).obj t) :
    (BK.get T X (toEnd T X c) j).app t (a,ULift.up (𝟙 t.unop)) =
    oriented T X (n := t.unop.len) c j a := by
  rw [get_toEnd]
  change oriented T X (n := t.unop.len) ((fiber T X).map (𝟙 t.unop).op c) j a = _
  rw [op_id,FunctorToTypes.map_id_apply]

def compare : fiber T X ⟶ SSet.uliftFunctor.{u+1}.obj (BK.total T X) where
  app _ c := ULift.up (toEnd T X c)
  naturality := by
    intro t s θ
    funext c
    apply ULift.ext
    apply BK.read_ext T X (P := BK.domain (BK.Idx X) s)
    intro j
    change BK.get T X (toEnd T X ((fiber T X).map θ c)) j =
      BK.get T X ((BK.total T X).map θ (toEnd T X c)) j
    rw [BK.get_map,get_toEnd,get_toEnd]
    apply NatTrans.ext
    funext r p
    change oriented T X (n := r.unop.len) ((fiber T X).map p.2.down.op ((fiber T X).map θ c)) j p.1 =
      oriented T X (n := r.unop.len) ((fiber T X).map (p.2.down ≫ θ.unop).op c) j p.1
    rw [op_comp,FunctorToTypes.map_comp_apply]
    rfl

end GLCFoundations.FieldStages.Weights
