import GLCRightExactColimit
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open ConeTrack SimplicialModule Spaces.Straight
open SpaceBridge (plain forward)

abbrev underlyingHom (A : Ch k) := maps A ⋙ forgetToSSet k

/-- Actual right slice fibers. Postcompose every mixed path in a simplex. -/
def rights (A : Ch k) : Ch k ⥤ SSet.{u+1} where
  obj X := rightMaps k X A
  map {X Y} f := (rightIso k X A).hom ≫
    Right.model.map ((underlyingHom A).map f) ≫ (rightIso k Y A).inv
  map_id X := by
    rw [CategoryTheory.Functor.map_id]
    erw [Right.model.map_id,id_comp,Iso.hom_inv_id]
  map_comp {X Y Z} f g := by
    rw [Functor.map_comp,Functor.map_comp,assoc,assoc,assoc,Iso.inv_hom_id_assoc]

theorem post (f : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
    (rights A).map f = Right.whisker (𝟙 A) f :=
  FiberCone.rightPush_whisker k A f

variable (A D)

abbrev stages := D ⋙ rights A
abbrev target := (rights A).mapCocone (colimit.cocone D)
abbrev depot := Right.model.{u,u+1}.obj (plain A D).pt

def assembled : Cocone (stages A D) where
  pt := depot A D
  ι := {
    app i := (rightIso k (D.obj i) A).hom ≫ Right.model.map ((plain A D).ι.app i)
    naturality := by
      intro i j f
      change ((rightIso k (D.obj i) A).hom ≫ Right.model.map ((underlyingHom A).map (D.map f)) ≫
        (rightIso k (D.obj j) A).inv) ≫ _ = _ ≫ 𝟙 _
      rw [assoc,assoc,Iso.inv_hom_id_assoc,comp_id,← Functor.map_comp]
      exact congrArg (fun a => (rightIso k (D.obj i) A).hom ≫ Right.model.map a) ((plain A D).w f) }

def comparison : (assembled A D).pt ⟶ (target A D).pt :=
  Right.model.map (show (plain A D).pt ⟶ SpaceBridge.total D A from forward A D) ≫
    (rightIso k (point D) A).inv

theorem leg_eq (i : J) : (assembled A D).ι.app i ≫ comparison A D = (target A D).ι.app i := by
  unfold comparison
  change (_ ≫ Right.model.map ((plain A D).ι.app i)) ≫ _ = _
  rw [assoc,← assoc (Right.model.map _),← Functor.map_comp,SpaceBridge.square D i]
  rfl

variable [IsFiltered J]

def collect : IsColimit (assembled A D) := by
  let h := model_colimit (SpaceBridge.ordinary A D)
  let adjust (s : Cocone (stages A D)) : Cocone ((D ⋙ underlyingHom A) ⋙ Right.model.{u,u+1}) := {
    pt := s.pt
    ι := {
      app i := (rightIso k (D.obj i) A).inv ≫ s.ι.app i
      naturality := by
        intro i j f
        change Right.model.map ((underlyingHom A).map (D.map f)) ≫ _ = _ ≫ 𝟙 _
        rw [comp_id,← s.w f]
        change _ = _ ≫ ((rightIso k (D.obj i) A).hom ≫ _ ≫ _) ≫ _
        rw [assoc (rightIso k (D.obj i) A).hom,Iso.inv_hom_id_assoc,assoc] } }
  refine { desc := fun s => h.desc (adjust s)
           fac := ?_
           uniq := ?_ }
  · intro s i
    change ((rightIso k (D.obj i) A).hom ≫ _) ≫ _ = _
    rw [assoc];erw [h.fac (adjust s) i]
    exact Iso.hom_inv_id_assoc _ _
  intro s m hm
  apply h.uniq (adjust s)
  intro i
  change _ = (rightIso k (D.obj i) A).inv ≫ s.ι.app i
  rw [← hm]
  exact (Iso.inv_hom_id_assoc _ _).symm

omit [IsFiltered J] in
theorem model_target {U V : SSet.{u+1}} (s : U ≅ V) {Z : SSet.{u+1}} {f : Z ⟶ V}
    (a : EquivMap f) : EquivMap (f ≫ s.inv) := by
  obtain ⟨g,h,p⟩ := a
  refine ⟨s.hom ≫ g,?_,?_⟩
  · rwa [assoc,Iso.inv_hom_id_assoc]
  have e := (p.pre s.hom).post s.inv
  simpa only [comp_id,Iso.hom_inv_id,assoc] using e

theorem perfect (p : PerfectNerve.Good A) : EquivMap (comparison A D) := by
  obtain ⟨g,⟨H,h,t,_⟩,⟨L,l,r,_⟩⟩ := SpaceBridge.based D p
  exact model_target _ (model_equiv (f:=show (plain A D).pt ⟶ SpaceBridge.total D A from forward A D)
    ⟨underlyingMap g,⟨H,h,t⟩,⟨L,l,r⟩⟩)

end GLCFoundations.RightExact
