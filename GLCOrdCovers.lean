import GLCOrdChoices
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}

theorem base_from_face (g : naturals ⟶ mixed S (m+1)) (c : naturals ⟶ S)
    (w : Shell (under c) m)
    (h : ∀ j, g ≫ reindex S (SimplexCategory.δ j) = (w.face j).cells) :
    g ≫ Cocones.diagram S (m+1) = c := by
  have u : reindex S (SimplexCategory.δ (0 : Fin (m+2))) ≫
      Cocones.diagram S m = Cocones.diagram S (m+1) := by
    apply NatTrans.ext
    funext t
    change S.map (both (𝟙 ⦋t.unop.len⦌) (SimplexCategory.δ 0)).op ≫ S.map (front _ m).op =
      S.map (front _ (m+1)).op
    rw [← Functor.map_comp,← op_comp,front_both,Category.id_comp]
  rw [← u,← Category.assoc,h]
  exact (w.face 0).base

/-- Restriction of full cocone spaces has the right lifting property
against every simplicial boundary, with the prescribed parameter tip. -/
theorem covers [SSet.Quasicategory S] {c : naturals ⟶ S} {e : spine ⟶ S}
    (q : inclusion ≫ c = e) : Covers (Cocones.restrict inclusion q) := by
  constructor
  · intro x
    obtain ⟨g,u,v,h⟩ := Conditions.extend x.tip (vertexConditions c) x.cells x.tail
      (fun t z => (congrFun (NatTrans.congr_app x.base t) z).trans
        (congrFun (NatTrans.congr_app q.symm t) z))
    have b : g ≫ Cocones.diagram S 0 = c := by
      apply NatTrans.ext
      funext t z
      exact h t z
    refine ⟨⟨x.tip,g,b,v⟩,?_⟩
    apply ConeData.ext
    · rfl
    exact u
  intro m w y hy
  have j (t) (x : spine.obj t) : (shellConditions w).fits (inclusion.app t x) (y.cells.app t x) :=
    fun k => congrFun (NatTrans.congr_app (congrArg ConeData.cells (hy k)) t) x
  obtain ⟨g,u,v,h⟩ := Conditions.extend y.tip (shellConditions w) y.cells y.tail j
  have e (k) : g ≫ reindex S (SimplexCategory.δ k) = (w.face k).cells := by
    apply NatTrans.ext
    funext t z
    exact h t z k
  refine ⟨⟨y.tip,g,base_from_face g c w e,v⟩,?_,?_⟩
  · intro k
    apply ConeData.ext
    · have a := congrArg ConeData.tip (hy k)
      exact a
    exact e k
  apply ConeData.ext
  · rfl
  exact u

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
