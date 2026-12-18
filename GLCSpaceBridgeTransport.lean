import GLCSpaceBridgeEdge
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

open Cylinder
open CoherentNerve.Span.Under (RightInitial)
variable {S L : SSet.{u+1}}

theorem endpoints (e : S _⦋1⦌) (a : S _⦋2⦌) (h : S.δ 2 a = e)
    (l : S.δ 1 a = S.σ 0 (S.δ 1 e)) :
    S.δ 1 (S.δ 0 a) = S.δ 0 e ∧ S.δ 0 (S.δ 0 a) = S.δ 1 e := by
  constructor
  · rw [← show S.δ 0 (S.δ 2 a) = S.δ 1 (S.δ 0 a) from congrFun (S.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) a,h]
  rw [← show S.δ 0 (S.δ 1 a) = S.δ 0 (S.δ 0 a) from congrFun (S.δ_comp_δ (i := (0 : Fin 2)) le_rfl) a,l]
  exact congrFun (S.δ_comp_σ_self (i := (0 : Fin 1))) _

/-- Lift the first inverse triangle to carry initiality back as well. -/
theorem initial_iff (p : L ⟶ S) (hp : Lifting.BeforeLast p)
    (e : L _⦋1⦌) (w : Witness S (p.app _ e)) :
    RightInitial (X := L) (L.δ 1 e) ↔ RightInitial (X := L) (L.δ 0 e) := by
  refine ⟨push_initial p hp e w,fun g => ?_⟩
  obtain ⟨a,b,ha,hb,hc,da,db⟩ := w
  have r := endpoints _ _ ha da
  have inv : Witness S (S.δ 0 a) :=
    ⟨b,a,hc.symm,rfl,hb.trans ha.symm,by rw [r.1,db],by rw [r.2,da]⟩
  let d := L.σ 0 (L.δ 1 e)
  let v : Span.Under.Fan L (0 : Fin 3) := {
    face j _ := if j = 2 then e else d
    overlap := by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (hi rfl)
        | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
        | exact (congrFun (L.δ_comp_σ_succ (i := (0 : Fin 1))) _).symm }
  have m : (v.map p).Matches a := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact da.trans ((congrFun (p.naturality (SimplexCategory.σ 0).op) _).trans
        (congrArg (S.σ 0) (congrFun (p.naturality (SimplexCategory.δ 1).op) e))).symm
    exact ha
  obtain ⟨y,hy,ey⟩ := Assembly.relative_fan hp (by decide : (0 : Fin 3) < Fin.last 2) v a m
  have t := endpoints e y (hy 2 (by decide)) (hy 1 (by decide))
  have z : p.app _ (L.δ 0 y) = S.δ 0 a := (congrFun (p.naturality (SimplexCategory.δ 0).op) y).trans
    (congrArg (S.δ 0) ey)
  have h := push_initial p hp (L.δ 0 y) (z.symm ▸ inv)
  rw [t.1,t.2] at h
  exact h g

theorem transfer {F : J ⥤ Kan.{u}} (z w : Cocone F) (u : z.pt ⟶ w.pt)
    (h : ∀ j, z.ι.app j ≫ u = w.ι.app j) (v : Witness Spaces.nerve (edge u)) :
    IsColimitVertex (diagram F) (coneOf z) ↔ IsColimitVertex (diagram F) (coneOf w) := by
  letI := Spaces.quasicategory.{u}
  have b := initial_iff (target _) (Assembly.target_lifts _) (compare z w u h)
  change Witness Spaces.nerve (compare z w u h).tip → _ at b
  rw [apex,start,finish] at b
  exact b v

end GLCFoundations.FilteredField.SpaceBridge
