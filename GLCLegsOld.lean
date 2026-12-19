import GLCLegsWindow
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {b : ConeData d 0}

theorem backFace (j : Fin 2) :
    both (𝟙 ⦋0⦌) (SimplexCategory.δ j) = SimplexCategory.δ j.succ := by
  ext i : 3
  fin_cases j <;> fin_cases i <;> rfl

theorem topFace : back 0 1 = SimplexCategory.δ 0 := by
  ext i : 3
  fin_cases i <;> rfl

theorem faces (v : (Out b b) _⦋0⦌) (z : K _⦋0⦌) :
    ∃ T : S _⦋2⦌, S.δ 2 T = b.cells.app _ z ∧ S.δ 0 T = v.val.tip ∧
      S.δ 1 T = b.cells.app _ z := by
  refine ⟨v.val.cells.app _ z,?_,?_,?_⟩
  · have e := congrFun (NatTrans.congr_app (congrArg ConeData.cells
      (Assembly.start_zero v)) (op ⦋0⦌)) z
    change S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))).op _ = _ at e
    rw [backFace] at e
    exact e
  · have e := congrFun (NatTrans.congr_app v.val.tail (op ⦋0⦌)) z
    change S.map (back 0 1).op _ = _ at e
    rw [topFace] at e
    exact e
  · have e := congrFun (NatTrans.congr_app (congrArg ConeData.cells
      (Assembly.target_zero v)) (op ⦋0⦌)) z
    change S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))).op _ = _ at e
    rw [backFace] at e
    exact e

theorem old (p : S _⦋1⦌) (l : b.cells = Assembly.constant K (X:=mixed S 0) p)
    (i : S.δ 1 p = b.tip) (j : S.δ 0 p = b.tip)
    (T : S _⦋2⦌) (a₂ : S.δ 2 T = p) (a₀ : S.δ 0 T = p) (a₁ : S.δ 1 T = p) :
    ∃ v : (Out b b) _⦋0⦌, v.val.tip = p := by
  let a := Assembly.constant K (X:=mixed S 1) T
  have eq (q : Fin 2) : a ≫ reindex S (SimplexCategory.δ q) = b.cells := by
    rw [l]
    apply NatTrans.ext
    funext t x
    refine (Assembly.point_map (reindex S (SimplexCategory.δ q)) T t).trans
      (congrArg (fun v : (mixed S 0) _⦋0⦌ => Cylinder.point v t) ?_)
    change S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ q)).op T = p
    rw [backFace]
    fin_cases q
    · exact a₁
    · exact a₂
  have e : reindex S (SimplexCategory.δ (1 : Fin 2)) ≫ Cocones.diagram S 0 = Cocones.diagram S 1 := by
    apply NatTrans.ext
    funext t
    change S.map (both (𝟙 ⦋t.unop.len⦌) (SimplexCategory.δ (1 : Fin 2))).op ≫
      S.map (front _ 0).op = S.map (front _ 1).op
    rw [← Functor.map_comp,← op_comp,front_both,Category.id_comp]
  have base : a ≫ Cocones.diagram S 1 = d := by rw [← e,← Category.assoc,eq,b.base]
  have tail : a ≫ Cocones.apex S 1 = fixed K p := by
    apply NatTrans.ext
    funext t x
    refine (Assembly.point_map (Cocones.apex S 1) T t).trans ?_
    change S.map (back 0 1).op T = p
    rw [topFace]
    exact a₀
  let u : ConeData d 1 := ⟨p,a,base,tail⟩
  have s : (under d).δ 1 u = b := ConeData.ext i (eq 1)
  have w : (under d).δ 0 u = b := ConeData.ext j (eq 0)
  refine ⟨⟨u,?_,?_⟩,rfl⟩
  · erw [Lifting.initial_face]
    exact s.trans (Assembly.point_zero (X:=under d) b).symm
  · erw [show Right.tip 0 = SimplexCategory.δ 0 from by ext i : 3; fin_cases i; rfl]
    exact w

end GLCFoundations.FilteredField.Legs
