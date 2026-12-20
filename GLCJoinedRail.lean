import GLCJoinedLane
import GLCJoinedHead
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace GLCFoundations.Spaces.Resolution
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open EndpointPath (I)
open PathExtension (endpoint)
open LiftWindow (Walk Shade rail Marked Box vertical tone time ordered forgetShade prolong)
open CommaFinal (act)
open Cylinder (Witness)
open SpaceBridge (coneOf)
open FieldStages.Weights.Telescope.Idem
variable {J : Type u} [PartialOrder J] {D E : J ⥤ Kan.{u}}
  {t : SimplexCategoryᵒᵖ} {n : ℕ}

def liftRails : Walk J ⥤ Walk (WithTop J) where
  obj z := (z.1,z.2)
  map f := (homOfLE (WithTop.coe_le_coe.mpr (leOfHom f.1)),f.2)
  map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

def peak : Cocone (liftRails (J:=J)) where
  pt := (⊤,.mark 1)
  ι := {app := fun _ => (homOfLE le_top,PUnit.unit)
        naturality := fun _ _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)}

def side (b : Fin 2) : Cocone (level (J:=J) b) where
  pt := ⟨⊤,1⟩
  ι := {app := fun _ => homOfLE ⟨le_top,show b ≤ 1 from Fin.le_last b⟩
        naturality := fun _ _ _ => Subsingleton.elim _ _}

variable [IsFiltered J]
theorem over (G : Lane J ⥤ Kan.{u}) (d : shape (Walk (WithTop J)) ⟶ nerve.{u})
    (e : act embed ≫ d = SpaceBridge.diagram G) (b : Fin 2) :
    IsColimitVertex _ ((capped peak).baseCone d) ↔
    IsColimitVertex _ (coneOf (G.mapCocone (side b))) := by
  letI := quasicategory.{u}
  refine (CommaFinal.detect (rail J b) _ ((capped peak).baseCone d)).trans ?_
  have w : (Cocones.restrict (act (rail J b)) rfl).app (op ⦋0⦌) ((capped peak).baseCone d) =
      (capped (embed.mapCocone (side b))).baseCone d := by
    apply ConeData.ext
    · rfl
    apply NatTrans.ext
    funext t a
    rfl
  rw [w]
  exact post_iff (side b) G embed d e

theorem rails (G : Lane J ⥤ Kan.{u})
    (h : ∀ i, Witness nerve (edge (G.map (rise i)))) :
    IsColimitVertex _ (coneOf (G.mapCocone (side 0))) ↔
    IsColimitVertex _ (coneOf (G.mapCocone (side 1))) := by
  have v : Marked (J:=WithTop J) (S:=nerve.{u}) (prism G) := by
    intro i
    rw [prism_edge];exact h _
  obtain ⟨d,e⟩ := keep_order G v
  exact (over G d e 0).symm.trans (over G d e 1)

omit [IsFiltered J] in
theorem rename {X Y : J ⥤ Kan.{u}} (c : Cocone X) (z : Cocone Y)
    (o : ∀ i, X.obj i = Y.obj i)
    (f : ∀ i j (p : i ⟶ j), X.map p = eqToHom (o i) ≫ Y.map p ≫ eqToHom (o j).symm)
    (r : c.pt = z.pt) (g : ∀ i, c.ι.app i = eqToHom (o i) ≫ z.ι.app i ≫ eqToHom r.symm) :
    IsColimitVertex _ (coneOf c) ↔ IsColimitVertex _ (coneOf z) := by
  have w := CategoryTheory.Functor.ext (F:=X) (G:=Y) o f
  subst Y
  have e : c = z := by
    obtain ⟨x,a⟩ := c
    obtain ⟨y,b⟩ := z
    change x = y at r
    subst y
    have : a = b := by
      apply NatTrans.ext
      funext i
      exact (g i).trans ((id_comp _).trans (comp_id _))
    subst b
    rfl
  rw [e]

theorem transport (c : Cocone E) (a : D ⟶ E)
    (w : ∀ i, Witness nerve (edge (a.app i))) :
    IsColimitVertex _ (coneOf (along a c)) ↔ IsColimitVertex _ (coneOf c) := by
  have v (i) : Witness nerve (edge ((linked c a).map (rise i))) := by
    cases i using WithTop.recTopCoe with
    | top =>
      change Witness nerve (edge (𝟙 c.pt))
      rw [ConeRotation.identity_edge]
      exact Capped.identity _
    | coe i =>
      have h : (linked c a).map (rise i) = a.app i := by
        change connect a c (le_refl (i : WithTop J)) (Fin.zero_le 1) = _
        rw [connect,dif_pos rfl,dif_neg (by decide : (1:Fin 2) ≠ 0)]
        change 𝟙 _ ≫ a.app i ≫ E.map (𝟙 i) ≫ 𝟙 _ = _
        rw [E.map_id,comp_id,id_comp,comp_id]
      rw [h]
      exact w _
  refine Iff.trans (rename ((linked c a).mapCocone (side 0)) (along a c)
    (fun _ => rfl) ?_ rfl ?_).symm ((rails (linked c a) v).trans
      (rename _ c (fun _ => rfl) ?_ rfl ?_))
  · intro i j f
    change connect a c (WithTop.coe_le_coe.mpr (leOfHom f)) (le_refl 0) = _
    rw [connect,dif_pos rfl,dif_pos rfl]
    rfl
  · intro i
    change connect a c (show (i : WithTop J) ≤ ⊤ from le_top) (Fin.zero_le 1) = _
    rw [connect,dif_pos rfl,eqToHom_refl,eqToHom_refl,id_comp]
    exact ((id_comp _).trans (comp_id _)).symm
  · intro i j f
    change connect a c (WithTop.coe_le_coe.mpr (leOfHom f)) (le_refl 1) = _
    rw [connect,dif_neg (by decide : (1:Fin 2) ≠ 0)]
    rfl
  intro i
  change connect a c (show (i : WithTop J) ≤ ⊤ from le_top) (le_refl 1) = _
  rw [connect,dif_neg (by decide : (1:Fin 2) ≠ 0),eqToHom_refl,eqToHom_refl,id_comp]
  exact ((id_comp _).trans (comp_id _)).symm

end GLCFoundations.Spaces.Resolution
