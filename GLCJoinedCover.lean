import GLCJoinedLift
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
variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {t r q : SimplexCategoryᵒᵖ}
  {P X Y : SSet.{u}} {i j l : Finset J}

open SpaceBridge (coneOf)
open SimplicialCategory CoherentNerve.Corner
open FieldStages.Weights.Telescope.Idem
namespace Agreement
open Subsets FieldStages.Weights

abbrev image (c : Cocone D) : Data D 0 := coneOf c

theorem leg (c : Cocone D) (s : Finset J) :
    raw (image c) (ComposableArrows.mk₀ s) = edge (c.ι.app s) := by
  let p := SpaceBridge.append c (ComposableArrows.mk₀ s)
  change nerve.map (Transfer.single 0).op (strict p.word) = _
  rw [show Transfer.single 0 = 𝟙 ⦋1⦌ from by ext a : 3;fin_cases a <;> rfl,
    op_id,FunctorToTypes.map_id_apply]
  apply congrArg (@strict Kan.{_} _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  change p.extend (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = 𝟙 _ ≫ c.ι.app s ≫ 𝟙 _
  rw [id_comp,comp_id,Patch.extend,dif_neg (by decide : ¬ (1 : Fin 2).val < 0+1),
    dif_pos (by decide : (0 : Fin 2).val < 0+1)]
  change (𝟙 _ ≫ c.ι.app s) ≫ 𝟙 _ = _
  rw [id_comp,comp_id]

theorem agrees (c : Cocone D) : spread c (overEdge (𝟙 c.pt)) = image c := by
  apply encode.injective
  unfold spread
  change Sigma.mk _ (view (build _)) = Sigma.mk _ (view _)
  rw [view_build]
  have v : (overEdge (𝟙 c.pt)).tip = (image c).tip := by
    apply simplicialNerveVertices.injective
    rfl
  apply same_entry _ _ v
  intro p d i j t u w
  have e : j = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  subst j
  change (Bridge.pre (c.ι.app (d.obj i.down)) c.pt).app t
    (((singleCell (overEdge (𝟙 c.pt))).read.run (first 0)).app t w) =
      (Subsets.read (image c) d i (first 0)).app t (u,w)
  erw [overEdge_read,apply_pre,comp_id]
  have h : ((view (image c)).atVertex (first 0)).Flat := by intro p d i t u v w; rfl
  refine (Eq.trans ?_ (((view (image c)).atVertex (first 0)).constant_value h d u w).symm)
  let x := ComposableArrows.mk₀ (d.obj i.down)
  exact (Span.same_val (x := L 0 (first 0)) (y := R 0 (first 0)) (leg c (d.obj i.down))
    (src (image c) x _) (dst (image c) x _) rfl rfl (splice (Subsets.seed t) w)).symm

theorem coherent (F : Joined.Cover J) :
    IsColimitVertex (SpaceBridge.diagram F.D) (coneOf F.c) := by
  have e := Joined.initial F
  unfold Joined.origin at e
  rw [agrees] at e
  exact e
end Agreement

def replacement (D : Finset J ⥤ Kan.{u}) : Finset J ⥤ Kan.{u} where
  obj i := ⟨part D i,by letI := (D.obj i).kan;exact fibrant (local_fills D i)⟩
  map f := push D (leOfHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

def projection (D : Finset J ⥤ Kan.{u}) : replacement D ⟶ D where
  app i := drop D i
  naturality _ _ f := push_drop D (leOfHom f)

variable {c : Cocone D} (hc : IsColimit (forget.mapCocone c))

def joined (hc : IsColimit (forget.mapCocone c)) : Cocone (replacement D) where
  pt := ⟨all D,by letI := c.pt.kan; exact fibrant (fills (global_boundary hc))⟩
  ι := { app := fun i => (part D i).ι, naturality := fun _ _ _ => rfl }

def panel (hc : IsColimit (forget.mapCocone c)) (z : ∀ t, (all D).obj t → (D.obj ⊥).val.obj t) :
    Subsets.Joined.Cover J where
  D := replacement D
  c := joined hc
  inject _ _ _ _ h := Subtype.ext h
  total t x := ⟨(tag x).atS,⟨x,le_refl (tag x).atS⟩,rfl⟩
  meet := by
    rintro s b t x ⟨⟨y,hy⟩,rfl⟩ ⟨⟨v,hv⟩,e⟩
    change v = y at e
    subst v
    exact ⟨⟨y,show (tag y).atS ≤ s ⊓ b from le_inf hy hv⟩,rfl⟩
  base t x := (inverse (local_fills D ⊥)).choose.app t (z t x)

def along {L : Type u} [SmallCategory L] {U V : L ⥤ Kan.{u}} (a : U ⟶ V)
    (w : Cocone V) : Cocone U where
  pt := w.pt
  ι := a ≫ w.ι

include hc in
theorem precursor (z : ∀ t, (all D).obj t → (D.obj ⊥).val.obj t) :
    IsColimitVertex _ (coneOf (along (projection D) c)) := by
  refine (SpaceBridge.transfer (joined hc) (along (projection D) c)
    (show (joined hc).pt ⟶ c.pt from send c) (fun i => (square c i).symm)
    (marked _ (fills (global_boundary hc)))).mp ?_
  exact Agreement.coherent (panel hc z)

end GLCFoundations.Spaces.Resolution
