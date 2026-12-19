import GLCRungsMore
import GLCRungsColor
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

variable {W : K.Subcomplex} (c : EndCap W.ι)
open ChartColimit (fold Normal)
open CoherentNerve.Right (initial tip extend)

/-- The subcomplex spanned by all the specified mixed cells. -/
def fan : K.Subcomplex where
  obj t x := ∃ (n : ℕ) (a : (W : SSet) _⦋n⦌) (f : ⦋t.unop.len⦌ ⟶ ⦋n+1⦌),
    K.map f.op (c.add a) = x
  map θ _ h := by
    obtain ⟨n,a,f,rfl⟩ := h
    exact ⟨n,a,Right.arr θ.unop ≫ f,FunctorToTypes.map_comp_apply _ _ _ _⟩

theorem sub_fan : W ≤ fan c :=
  fun t x h => ⟨t.unop.len,⟨x,h⟩,initial _,c.head _⟩

theorem put (a : (W : SSet) _⦋n⦌) : c.add a ∈ (fan c).obj (op ⦋n+1⦌) :=
  ⟨n,a,𝟙 _,by rw [op_id];exact FunctorToTypes.map_id_apply K _⟩

def grow (x : K _⦋m⦌) : K _⦋m+1⦌ :=
  if h : x ∈ W.obj _ then c.add ⟨x,h⟩ else K.map (repeatLast m).op x

variable (freshTip : c.top ∉ W.obj (op ⦋0⦌))
include freshTip

theorem last_out (a : (W : SSet) _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n+1⦌)
    (h : f.toOrderHom (Fin.last _) = Fin.last _) :
    K.map f.op (c.add a) ∉ W.obj _ := by
  intro p
  apply freshTip
  have e : K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last _)).op (K.map f.op (c.add a)) ∈ W.obj _ :=
    W.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last _)).op p
  rw [← FunctorToTypes.map_comp_apply,← op_comp,
    show SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last _) ≫ f = tip n from by ext i : 3;exact h,
    c.tail] at e
  exact e

/-- All old cells extend by the chosen cone. All mixed cells repeat
their last vertex. This proves compatibility even with repeated faces. -/
theorem compute (a : (W : SSet) _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n+1⦌) :
    grow c (K.map f.op (c.add a)) = K.map (more f).op (c.add a) := by
  by_cases h : f.toOrderHom (Fin.last _) = Fin.last _
  · rw [grow,dif_neg (last_out c freshTip a f h),more_repeat f h,op_comp,
      FunctorToTypes.map_comp_apply]
  obtain ⟨g,rfl⟩ := only_old f h
  rw [more_front,op_comp,FunctorToTypes.map_comp_apply,c.head,grow,
    dif_pos (show K.map g.op (W.ι.app _ a) ∈ W.obj _ from W.map g.op a.property)]
  exact c.pull g a

theorem inside (x : (fan c : SSet) _⦋m⦌) : grow c x.val ∈ (fan c).obj _ := by
  obtain ⟨_,n,a,f,rfl⟩ := x
  rw [compute c freshTip a f]
  exact ⟨n,a,more f,rfl⟩

def close (freshTip : c.top ∉ W.obj (op ⦋0⦌)) (y : (W : SSet) _⦋0⦌) : EndCap (𝟙 (fan c : SSet)) where
  top := ⟨c.top,0,y,tip _,c.tail y⟩
  add x := ⟨grow c x.val,inside c freshTip x⟩
  head := by
    rintro m ⟨_,n,a,f,rfl⟩
    apply Subtype.ext
    change K.map (initial m).op (grow c _) = _
    rw [compute c freshTip a f,← FunctorToTypes.map_comp_apply,← op_comp,
      show initial m ≫ more f = f from by ext i : 3;exact more_old _ _]
    rfl
  tail := by
    rintro m ⟨_,n,a,f,rfl⟩
    apply Subtype.ext
    change K.map (tip m).op (grow c _) = _
    rw [compute c freshTip a f,← FunctorToTypes.map_comp_apply,← op_comp,
      show tip m ≫ more f = tip n from by ext i : 3;exact more_new _]
    exact c.tail a
  pull := by
    rintro m l θ ⟨_,n,a,f,rfl⟩
    apply Subtype.ext
    change grow c (K.map θ.op (K.map f.op (c.add a))) = K.map (extend θ).op (grow c _)
    rw [compute c freshTip a f,← FunctorToTypes.map_comp_apply,← op_comp,
      compute c freshTip,more_pre,op_comp,FunctorToTypes.map_comp_apply]

theorem normal (y : (W : SSet) _⦋0⦌) : Normal (close c freshTip y) := by
  constructor
  · apply Subtype.ext
    change grow c c.top = K.map (SimplexCategory.σ 0).op c.top
    rw [grow,dif_neg freshTip,show repeatLast 0 = SimplexCategory.σ 0 from by
      ext i : 3;exact Subsingleton.elim (α:=Fin 1) _ _]
  intro n a
  have no : grow c a.val ∉ W.obj _ := fun h =>
    freshTip (by
      have w : K.map (tip n).op (grow c a.val) ∈ W.obj _ := W.map (tip n).op h
      rw [show K.map (tip n).op (grow c a.val) = c.top from
        congrArg Subtype.val ((close c freshTip y).tail a)] at w
      exact w)
  apply Subtype.ext
  change grow c (grow c a.val) = K.map (fold n).op (grow c a.val)
  rw [grow,dif_neg no]
  rfl

end GLCFoundations.Rungs
