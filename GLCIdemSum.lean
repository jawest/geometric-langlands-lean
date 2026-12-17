import GLCIdemIndex
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}
open Preadditive CochainComplex HomComplex
variable (p : X ⟶ X) (h : p ≫ p = p)

abbrev copies (X : Ch k) (_ : ℕ) := X
abbrev total (X : Ch k) := sum (copies X)
abbrev atIndex (X : Ch k) (n : ℕ) : X ⟶ total X := inc (copies X) n
abbrev delta := diff (repeatMap p)
abbrev tel := telescope (repeatMap p)
abbrev headMap : X ⟶ tel p := legMap (repeatMap p) 0

theorem component_ext {a b : total X ⟶ Y}
    (e : ∀ i, atIndex X i ≫ a = atIndex X i ≫ b) : a = b :=
  Sigma.hom_ext (f := family (copies X)) a b (fun i => e i.down)

theorem row_delta (i) :
    atIndex X i ≫ delta p = atIndex X i - p ≫ atIndex X (i+1) :=
  Compact.on_diff (repeatMap p) i

/-- Finite prefix on each input summand. -/
def partialSum : ℕ → (X ⟶ total X)
  | 0 => p ≫ atIndex X 0
  | i+1 => partialSum i + p ≫ atIndex X (i+1)

def back : total X ⟶ total X :=
  Sigma.desc (f := family (copies X)) (fun i => atIndex X i.down - partialSum p i.down)

theorem row_back (i) :
    atIndex X i ≫ back p = atIndex X i - partialSum p i := by
  rw [back,atIndex,inc,Sums.inj,Sigma.ι_desc]

include h in
theorem partial_fixed (i) : p ≫ partialSum p i = partialSum p i := by
  induction i with
  | zero => rw [partialSum,← assoc,h]
  | succ i ih => rw [partialSum,comp_add,ih,← assoc p p,h]

include h in
theorem partial_delta (i) :
    partialSum p i ≫ delta p = p ≫ atIndex X 0 - p ≫ atIndex X (i+1) := by
  induction i with
  | zero => rw [partialSum,assoc,row_delta,comp_sub,← assoc p p,h]
  | succ i ih =>
    rw [partialSum,add_comp,ih,assoc,row_delta,comp_sub,← assoc p p,h]
    abel

include h in
theorem left_inverse : delta p ≫ back p = 𝟙 _ := by
  apply component_ext
  intro i
  rw [← assoc,row_delta,sub_comp,assoc,row_back,row_back,comp_sub,partial_fixed p h,
    partialSum,comp_id]
  abel

include h in
theorem right_row (i) :
    atIndex X i ≫ back p ≫ delta p = atIndex X i - p ≫ atIndex X 0 := by
  rw [← assoc,row_back,sub_comp,row_delta,partial_delta p h]
  abel

def fold (q : X ⟶ Y) : total X ⟶ Y :=
  Sigma.desc (f := family (copies X)) (fun _ => q)

theorem row_fold (q : X ⟶ Y) (i) : atIndex X i ≫ fold q = q := by
  rw [fold,atIndex,inc,Sums.inj,Sigma.ι_desc]

theorem delta_fold (q : X ⟶ Y) (a : p ≫ q = q) : delta p ≫ fold q = 0 := by
  apply component_ext
  intro i
  rw [← assoc,row_delta,sub_comp,assoc,row_fold,row_fold,a,sub_self,comp_zero]

end GLCFoundations.FieldStages.Weights.Telescope.Idem
