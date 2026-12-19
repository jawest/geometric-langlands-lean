import GLCWideCriterion
import GLCCappedAbsolute
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
variable {E B M : SSet.{u+1}} {p : E ⟶ B}

/-- Transport round a triangle. A lift along the first edge ending at a
constant gives one along the diagonal ending at a constant. -/
theorem diagonal (hp : Cylinder.Left p) (u : B _⦋2⦌)
    (m : M ⟶ (fiber p (B.δ 1 (B.δ 2 u)) : SSet)) (f : M ⊗ 𝕀 ⟶ E)
    (hf : ∀ t x i, p.app t (f.app t (x,i)) = route (B.δ 2 u) i)
    (f0 : ∀ t x, f.app t (x,Span.clock t 0) = (m.app t x).val)
    (C : 𝟙_ SSet.{u+1} ⟶ E)
    (hC : ∀ t x, p.app t (C.app t x) = Cylinder.point (B.δ 0 (B.δ 2 u)) t)
    (f1 : ∀ t x, f.app t (x,Span.clock t 1) = C.app t PUnit.unit) :
    ∃ (W : M ⊗ 𝕀 ⟶ E) (D : 𝟙_ SSet ⟶ (fiber p (B.δ 0 (B.δ 1 u)) : SSet)),
      (∀ t x i, p.app t (W.app t (x,i)) = route (B.δ 1 u) i) ∧
      (∀ t x, W.app t (x,Span.clock t 0) = (m.app t x).val) ∧
      ∀ t x, W.app t (x,Span.clock t 1) = (D.app t PUnit.unit).val := by
  have l : B.δ 1 (B.δ 0 u) = B.δ 0 (B.δ 2 u) :=
    (SSet.δ_comp_δ_apply (Fin.zero_le (1 : Fin 2)) u).symm
  obtain ⟨A,hA,eA⟩ := advance hp (B.δ 0 u) l (inside C hC)
  let z := B.σ 0 (B.δ 1 u)
  have hd : B.δ 1 u = B.δ 1 z := (Fixed.face0 B (B.δ 1 u) 1).symm
  have hz : B.δ 2 z = B.σ 0 (B.δ 1 (B.δ 2 u)) := by
    have i : B.δ 1 (B.δ 1 u) = B.δ 1 (B.δ 2 u) :=
      (SSet.δ_comp_δ_apply (le_refl (1 : Fin 2)) u).symm
    rw [Fixed.face0,if_pos rfl,i]
  let b := ConeTrack.glue u z hd
  let L : M ⊗ 𝕀 ⟶ E := {
    app t x := (m.app t x.1).val
    naturality := fun _ _ φ => funext fun x => congrArg Subtype.val (congrFun (m.naturality φ) x.1) }
  let g (j : Fin 2) := if j = 0 then L else (ChosenFiniteProducts.toUnit M ▷ 𝕀) ≫ A
  have hb (t) (x : M.obj t) (i : EndpointPath.I.{u+1}.obj t) :
      p.app t (f.app t (x,i)) = b.app t (i,Span.clock t 0) := by
    refine (hf t x i).trans ?_
    symm
    refine (KanSquare.run_naturality u z hd (𝟙 _) (SimplexCategory.const _ _ 0) i.down).trans ?_
    rw [KanSquare.run_start_left]
    rfl
  have hg (j : Fin 2) (t) (x : M.obj t) (i : EndpointPath.I.{u+1}.obj t) :
      p.app t ((g j).app t (x,i)) = b.app t (Span.clock t j,i) := by
    fin_cases j
    · refine (m.app t x).property.trans ?_
      symm
      refine (KanSquare.run_naturality u z hd (SimplexCategory.const _ _ 0) (𝟙 _) i.down).trans ?_
      rw [KanSquare.run_start_right u z hd,hz]
      exact route_id i
    exact (hA t PUnit.unit i).trans (KanSquare.run_one_left u z i.down).symm
  obtain ⟨W,w,d⟩ := Cylinder.square hp b f g hb hg (by
    intro j t x
    fin_cases j
    · exact (f0 t x).symm
    exact (eA t PUnit.unit).trans (f1 t x).symm)
  have v : B.δ 0 (B.δ 0 u) = B.δ 0 (B.δ 1 u) :=
    (SSet.δ_comp_δ_apply (le_refl (0 : Fin 2)) u).symm
  refine ⟨W,inside (PathExtension.endpoint _ 1 ≫ A)
    (fun t x => (hA t x _).trans (route_end v)),?_,d 0,d 1⟩
  intro t x i
  refine (w t x i).trans ((KanSquare.run_one_right u z hd i.down).trans ?_)
  rw [show B.δ 0 z = B.δ 1 u from Fixed.face0 B _ 0]
  rfl


end GLCFoundations.FilteredField.Probe
