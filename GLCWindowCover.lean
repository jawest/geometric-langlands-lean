import GLCWindowPull
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Corner CoherentNerve.Cocones Filter
variable {K : SSet.{u+1}} {d : K ⟶ ambient k} {a b : ConeData d 0}

/-- The mixed face omitting the last apex vertex is the entire initial
face, after aligning the two ordinal length conventions. -/
abbrev side (n : ℕ) (i : Fin 2) := both (𝟙 ⦋n⦌) (SimplexCategory.δ i)

def align (n : ℕ) : ⦋1+n⦌ ⟶ block n 0 :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val,by
    have t : i.val < 1+n+1 := i.isLt
    change i.val < 0+n+1+1
    omega⟩, fun _ _ h => h⟩

theorem align_side (n : ℕ) : align n ≫ side n 1 = Right.initial (1+n) := by
  have h (i : Idx (0+n+1)) : (val (side n 1) i).val = i.val := by
    rcases blocks (p := n) (n := 0) i with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [side,both_front];rfl
    rw [side,both_back];fin_cases i;rfl
  ext i : 3
  exact Fin.ext (h (val (align n) i))

theorem terminal (n : ℕ) :
    Right.act (back n 1) (Right.endPt.{u} 0) = Right.endPt (1+n) := by
  apply ULift.ext
  apply Fin.ext
  change n + 1 + 1 = 1 + n + 1
  omega

structure Local (W : I → K.Subcomplex) (a b : ConeData d 0) (T : Ch k) where
  covers : ∀ t (x : K.obj t), ∃ i, x ∈ (W i).obj t
  step : ∀ i, ConeData ((W i).ι ≫ d) 1
  tip : ∀ i, (step i).tip = edge (𝟙 T)
  left : ∀ i, (under _).δ 1 (step i) = (restrict (W i).ι rfl).app _ a
  right : ∀ i, (under _).δ 0 (step i) = (restrict (W i).ι rfl).app _ b

namespace Local
variable {W : I → K.Subcomplex} (c : Local W a b T)

def choose (x : K.obj t) (r : I) : {i : I // x ∈ (W i).obj t} :=
  if h : x ∈ (W r).obj t then ⟨r,h⟩ else ⟨_,(c.covers t x).choose_spec⟩

abbrev cell (x : K.obj t) (r : I) : (ambient k).obj (op (block t.unop.len 1)) :=
  (c.step (c.choose x r).val).cells.app t ⟨x,(c.choose x r).property⟩

theorem cell_eq (x : K.obj t) (r : I) (h : x ∈ (W r).obj t) :
    c.cell x r = (c.step r).cells.app t ⟨x,h⟩ := by
  unfold cell
  exact congrArg (fun i : {i : I // x ∈ (W i).obj t} =>
    (c.step i.val).cells.app t ⟨x,i.property⟩) (show c.choose x r = ⟨r,h⟩ from dif_pos h)

theorem face (x : K.obj t) (r : I) (i : Fin 2) :
    (ambient k).map (side t.unop.len i).op (c.cell x r) =
      (if i = 1 then a else b).cells.app t x := by
  fin_cases i
  · exact congrFun (NatTrans.congr_app (congrArg ConeData.cells (c.right (c.choose x r).val)) t)
      ⟨x,(c.choose x r).property⟩
  exact congrFun (NatTrans.congr_app (congrArg ConeData.cells (c.left (c.choose x r).val)) t)
    ⟨x,(c.choose x r).property⟩

theorem tail (x : K.obj t) (r : I) :
    (ambient k).map (back t.unop.len 1).op (c.cell x r) = edge (𝟙 T) :=
  (congrFun (NatTrans.congr_app (c.step (c.choose x r).val).tail t)
    ⟨x,(c.choose x r).property⟩).trans (c.tip _)

def batch (x : K.obj t) : Batch I T (1+t.unop.len) where
  val := c.cell x
  front r s := by rw [← align_side,op_comp,FunctorToTypes.map_comp_apply,
    FunctorToTypes.map_comp_apply,c.face,c.face]
  last r := by
    rw [← terminal]
    exact congrArg (fun v => v.obj (pt (Right.endPt 0))) (c.tail x r)

end Local

end GLCFoundations.FilteredField.Windows
