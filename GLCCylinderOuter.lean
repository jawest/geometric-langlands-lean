import GLCCylinderTerminal

/-! # The outer two-horn for the projection of a full cone category -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
open Reflection

/-- The omitted face may be zero, since prepending the first vertex
makes it an inner face. -/
theorem wing_zero [SSet.Quasicategory X] (w : Fan (D (D X)) (0 : Fin 3))
    (b : (D X) _⦋2⦌) (hb : (w.map (drop (D X))).Matches b) :
    ∃ t, w.Matches t ∧ (drop (D X)).app _ t = b := by
  have e : ((w.map (Dmap (drop X))).map (drop X)).Matches (X.δ 0 b) := by
    intro j hj
    refine (congrFun ((drop X).naturality (SimplexCategory.δ j).op) b).symm.trans ?_
    refine (congrArg (X.δ 0) (hb j hj)).trans ?_
    change X.δ 0 ((D X).δ 0 (w.face j hj)) = X.δ 0 (X.δ 0 (w.face j hj))
    rw [D_face]
    exact congrFun (X.δ_comp_δ (i := (0 : Fin 3)) le_rfl) (w.face j hj)
  obtain ⟨a,ha,r⟩ := drop_fan (by decide : (0 : Fin 3) < Fin.last 2) _ _ e
  obtain ⟨t,ht,_,s⟩ := join_edge (by decide : (0 : Fin 3) < Fin.last 2) w a b ha hb r
  exact ⟨t,ht,(D_face 0 t).trans s⟩

private theorem front {f : X _⦋1⦌} {x : X _⦋4⦌} {z : X _⦋3⦌}
    (e : (D (D X)).δ (2 : Fin 3) x = z)
    (h : X.map (Span.base 1).op z = f) : X.map (Span.base 2).op x = f := by
  change X.map (Span.shift (Span.shift (SimplexCategory.δ 2))).op x = z at e
  rw [← e,← FunctorToTypes.map_comp_apply,← op_comp,base_shift] at h
  exact h

theorem target_zero [SSet.Quasicategory X] (f g : X _⦋1⦌)
    (w : Fan (under f g) (0 : Fin 3)) (y : X _⦋2⦌) (h : (w.map (target f g)).Matches y) :
    ∃ t, w.Matches t ∧ (target f g).app _ t = y := by
  let L := w.map (wingLeft f g)
  let R := w.map (wingRight f g)
  have ht : ((L.map (drop (D X))).map (drop X)).Matches y := by
    intro j hj
    exact (h j hj).trans (tail_app (n := 1) (w.face j hj).left).symm
  obtain ⟨z,hz,ez⟩ := drop_fan (by decide : (0 : Fin 3) < Fin.last 2) _ _ ht
  have hr : (R.map (drop (D X))).Matches z := by
    intro j hj
    exact (hz j hj).trans (congrFun (NatTrans.congr_app (shared_map f g) _) (w.face j hj))
  obtain ⟨l,hl,el⟩ := wing_zero L z hz
  obtain ⟨r,hm,er⟩ := wing_zero R z hr
  have ef := front (hl 2 (by decide)) (w.face 2 (by decide)).front
  have eg := front (hm 2 (by decide)) (w.face 2 (by decide)).other
  have es : X.map (seam 2).op l = X.map (seam 2).op r :=
    (seam_app (X := X) (n := 2) l).symm.trans (el.trans (er.symm.trans (seam_app (X := X) (n := 2) r)))
  refine ⟨⟨l,r,ef,eg,es⟩,fun j hj => Joined.ext (hl j hj) (hm j hj),?_⟩
  exact (tail_app (X := X) (n := 2) l).symm.trans ((congrArg (X.δ 0) el).trans ez)

def RightTwo (p : E ⟶ X) : Prop :=
  ∀ (e d : E _⦋1⦌) (b : X _⦋2⦌), E.δ 0 e = E.δ 0 d →
    X.δ 0 b = p.app _ e → X.δ 1 b = p.app _ d →
    ∃ a : E _⦋2⦌, E.δ 0 a = e ∧ E.δ 1 a = d ∧ p.app _ a = b

private def outer (a b : E _⦋1⦌) (h : E.δ 1 a = E.δ 1 b) : Fan E (0 : Fin 3) where
  face j _ := if j = 2 then a else b
  overlap i j h' ha hb := by
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (ha rfl)
      | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h')
      | exact h

theorem source_two [SSet.Quasicategory X] (f g : X _⦋1⦌) :
    RightTwo (Reflection.source f g) := by
  letI := reverse_quasi X
  let U := under (S := reverse X) f g
  have ht (i : Fin 3) (a : U _⦋2⦌) :
      (over f g).δ i a = U.δ i.rev a := reverse_face i a
  intro e d b h he hd
  have u : U.δ 1 e = U.δ 1 d := by
    refine (reverse_face (S := U) 0 e).symm.trans ?_
    exact h.trans (reverse_face (S := U) 0 d)
  let w := outer (E := U) e d u
  have m : (w.map (Under.target (S := reverse X) f g)).Matches b := by
    intro j hj
    rw [reverse_face]
    fin_cases j
    · exact (hj rfl).elim
    · exact hd
    exact he
  obtain ⟨a,ha,ea⟩ := target_zero (X := reverse X) f g w b m
  exact ⟨a,(ht 0 a).trans (ha 2 (by decide)),(ht 1 a).trans (ha 1 (by decide)),ea⟩

end GLCFoundations.Cylinder
