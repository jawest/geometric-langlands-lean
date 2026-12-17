import GLCTransferProjection
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}
open Span.Under hiding under target

/-- Replace the apex edge by a homotopic chain map while keeping the
two entire cocones fixed. Fill the middle horn over the specified
homotopy triangle. -/
theorem adjust {L : SSet.{u+1}} {D : L ⟶ ambient k}
    (a : (under D) _⦋1⦌) {f g : X ⟶ Y} (e : a.tip = edge f)
    (h : gen g = gen f) :
    ∃ b : (under D) _⦋1⦌, (under D).δ 1 b = (under D).δ 1 a ∧
      (under D).δ 0 b = (under D).δ 0 a ∧ b.tip = edge g := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  let U := under D
  let y := U.δ 0 a
  let d := U.σ 0 y
  have c : U.δ 1 d = U.δ 0 a :=
    congrFun (U.δ_comp_σ_succ (i := (0 : Fin 1))) y
  let w : Fan U (1 : Fin 3) := {
    face i _ := if i = 0 then d else a
    overlap := by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (hi rfl)
        | exact False.elim (hj rfl)
        | exact c.symm }
  have p : gen g = gen (f ≫ 𝟙 Y) := by rw [comp_id,h]
  obtain ⟨u,r,t⟩ := (homotopy_iff_mappingEdge k _ _).mp ((mappingGen_eq_iff k _ _).mp p)
  obtain ⟨i,j,l⟩ := withPath_faces f (𝟙 Y) u t g r
  have m : (w.map (target D)).Matches (withPath f (𝟙 Y) u t) := by
    intro q hq
    fin_cases q
    · have hy : y.tip = CoherentNerve.vertex Y :=
        (congrArg ((ambient k).δ 0) e).trans (qedge f).tgt_eq
      exact j.trans ((ConeRotation.identity_edge Y).trans (congrArg ((ambient k).σ 0) hy.symm))
    · exact (hq rfl).elim
    exact i.trans e.symm
  obtain ⟨v,hv,hp⟩ := Assembly.relative_fan (Assembly.target_lifts D)
    (by decide : (1 : Fin 3) < Fin.last 2) w _ m
  have s : U.δ 2 v = a := hv 2 (by decide)
  have o : U.δ 0 v = d := hv 0 (by decide)
  refine ⟨U.δ 1 v,?_,?_,(congrArg ((ambient k).δ 1) hp).trans l⟩
  · exact (congrFun (U.δ_comp_δ (i := (1 : Fin 2)) le_rfl) v).symm.trans
      (congrArg (U.δ 1) s)
  exact (congrFun (U.δ_comp_δ (i := (0 : Fin 2)) le_rfl) v).trans
    ((congrArg (U.δ 0) o).trans (congrFun (U.δ_comp_σ_self (i := (0 : Fin 1))) y))

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
