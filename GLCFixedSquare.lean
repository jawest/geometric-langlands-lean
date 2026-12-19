import GLCFixedLoop
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Fixed
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
open SpaceBridge
open MonoidalCategory
open CoherentNerve.Span (reverse)
open Cylinder (point route route_start route_end route_id advance fiber inside revTime revMap)
local notation "𝕀" => EndpointPath.I
variable {E B M : SSet.{u+1}} {p : E ⟶ B} {q : B _⦋0⦌}

/-- Correct a homotopy over a moving source with a split return.
The result lives over the original point at every time. -/
theorem straighten (hp : Cylinder.Left p) (u : B _⦋2⦌) (hu : B.δ 1 u = B.σ 0 q)
    (m : M ⟶ (fiber p q : SSet)) (f : M ⊗ 𝕀 ⟶ E)
    (hf : ∀ t x i, p.app t (f.app t (x,i)) = route (B.δ 2 u) i)
    (f0 : ∀ t x, f.app t (x,Span.clock t 0) = (m.app t x).val)
    (C : 𝟙_ SSet.{u+1} ⟶ E)
    (hC : ∀ t x, p.app t (C.app t x) = Cylinder.point (B.δ 0 (B.δ 2 u)) t)
    (f1 : ∀ t x, f.app t (x,Span.clock t 1) = C.app t PUnit.unit) :
    ∃ (k : 𝟙_ SSet ⟶ (fiber p q : SSet)) (H : M ⊗ 𝕀 ⟶ (fiber p q : SSet)),
      (∀ t x, H.app t (x,Span.clock t 0) = m.app t x) ∧
      ∀ t x, H.app t (x,Span.clock t 1) = k.app t PUnit.unit := by
  have l : B.δ 1 (B.δ 0 u) = B.δ 0 (B.δ 2 u) :=
    (SSet.δ_comp_δ_apply (Fin.zero_le (1 : Fin 2)) u).symm
  have v : B.δ 0 (B.δ 0 u) = q :=
    (SSet.δ_comp_δ_apply (le_refl (0 : Fin 2)) u).symm.trans
      ((congrArg (B.δ 0) hu).trans (reflexive B q 0))
  obtain ⟨A,hA,eA⟩ := advance hp (B.δ 0 u) l (inside C hC)
  let z := B.σ 0 (B.σ 0 q)
  have hd : B.δ 1 u = B.δ 1 z := hu.trans (flat B q 1).symm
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
      rw [KanSquare.run_start_right u z hd,show B.δ 2 z = _ from flat B q 2]
      exact route_id i
    exact (hA t PUnit.unit i).trans (KanSquare.run_one_left u z i.down).symm
  obtain ⟨W,w,d⟩ := Cylinder.square hp b f g hb hg (by
    intro j t x
    fin_cases j
    · exact (f0 t x).symm
    exact (eA t PUnit.unit).trans (f1 t x).symm)
  refine ⟨inside (PathExtension.endpoint _ 1 ≫ A) (fun t x => (hA t x _).trans (route_end v)),
    inside W ?_,fun t x => Subtype.ext (d 0 t x),fun t x => Subtype.ext (d 1 t x)⟩
  intro t x
  refine (w t x.1 x.2).trans ((KanSquare.run_one_right u z hd x.2.down).trans ?_)
  rw [show B.δ 0 z = _ from flat B q 0]
  exact route_id x.2

end GLCFoundations.FilteredField.Fixed
