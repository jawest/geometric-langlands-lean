import GLCCylinderRelative
import GLCCospanLeft

/-! # The projection from simplices with a fixed leading vertex is a left fibration -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

theorem drop_fan [SSet.Quasicategory X] {i : Fin (n+3)} (hn : i < Fin.last (n+2))
    (w : Fan (D X) i) (y : X _⦋n+2⦌) (h : (w.map (drop X)).Matches y) :
    ∃ x, w.Matches x ∧ (drop X).app _ x = y := by
  obtain ⟨x,hx⟩ := (w.prepend y h).fill (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr hn)
  exact ⟨x,(w.prepend_matches y h x).mp hx⟩

theorem drop_horn [SSet.Quasicategory X] (i : Fin (n+1))
    (a : (Λ[n+1,i.castSucc] : SSet) ⟶ D X) (y : X _⦋n+1⦌)
    (h : ∀ j hj, X.δ j y = (drop X).app _ (a.app _ (SSet.horn.face _ j hj))) :
    ∃ x : (D X) _⦋n+1⦌, (drop X).app _ x = y ∧
      ∀ j hj, (D X).δ j x = a.app _ (SSet.horn.face _ j hj) := by
  cases n with
  | succ n =>
    obtain ⟨x,hx,e⟩ := drop_fan (Fin.castSucc_lt_last i) (Fan.read a) y h
    exact ⟨x,e,hx⟩
  | zero =>
    fin_cases i
    let z := a.app _ (SSet.horn.face _ 1 (by decide))
    have e : X.δ 1 y = X.δ 0 z := h 1 (by decide)
    let w : Fan X (1 : Fin 3) := {
      face j _ := if j = 0 then y else z
      overlap := by
        intro j l hj ha hb
        fin_cases j <;> fin_cases l <;> first
          | exact False.elim (ha rfl)
          | exact False.elim (hb rfl)
          | exact e.symm }
    obtain ⟨x,hx⟩ := w.fill (by decide) (by decide)
    refine ⟨x,hx 0 (by decide),?_⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    rw [D_face]
    exact hx 2 (by decide)

def lead (x : (D X).obj t) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋t.unop.len+1⦌ 0).op x

theorem lead_map (φ : t ⟶ s) (x : (D X).obj t) : lead ((D X).map φ x) = lead x := by
  change X.map (SimplexCategory.const _ _ 0).op (X.map (shift (arr φ.unop)).op x) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp]
  rfl

variable (y : X _⦋0⦌)

def slice : (D X).Subcomplex where
  obj _ x := lead x = y
  map φ x h := (lead_map φ x).trans h

def out : (slice y : SSet) ⟶ X := (slice y).ι ≫ drop X

theorem out_left [SSet.Quasicategory X] : Left (out y) := by
  intro n i a d h
  obtain ⟨b,rfl⟩ := SSet.yonedaEquiv.symm.surjective d
  obtain ⟨x,hx,e⟩ := drop_horn i (a ≫ (slice y).ι) b (fun j hj =>
    (congrFun (NatTrans.congr_app h _) (SSet.horn.face _ j hj)).symm)
  have hy : lead x = y := by
    let j := Fin.last (n+1)
    have w := e j (Fin.castSucc_lt_last i).ne'
    refine (lead_map (SimplexCategory.δ j).op x).symm.trans ?_
    exact (congrArg lead w).trans (a.app _ (SSet.horn.face _ j (Fin.castSucc_lt_last i).ne')).property
  refine ⟨SSet.yonedaEquiv.symm (⟨x,hy⟩ : (slice y : SSet) _⦋n+1⦌),?_,?_⟩
  · apply SSet.horn.hom_ext
    intro j hj
    exact Subtype.ext (e j hj)
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact hx

end GLCFoundations.Cylinder
