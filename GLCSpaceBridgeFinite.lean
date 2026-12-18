import GLCSpaceBridgeImpose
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
variable {K L : SSet.{u}} {F : J ⥤ SSet.{u}} {z : Cocone F} [IsFiltered J]

theorem generators (h : IsColimit z) (fin : Finite (Cell K)) (f : K ⟶ z.pt) :
    ∃ j, ∃ w : Family K (F.obj j), ∀ v : Cell K, (z.ι.app j).app _ (w v) = f.app _ v.2.val := by
  letI := Fintype.ofFinite (Cell K)
  have lift (a : Cell K) : ∃ i, ∃ x : (F.obj i) _⦋a.1⦌, (z.ι.app i).app _ x = f.app _ a.2.val :=
    Types.jointly_surjective_of_isColimit (evalColimit h (op ⦋a.1⦌)) (f.app _ a.2.val)
  choose i x e using lift
  obtain ⟨j,p⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let a (v : Cell K) : i v ⟶ j := (p (Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩)).some
  let w : Family K (F.obj j) := fun v => (F.map (a v)).app _ (x v)
  have good (v : Cell K) : (z.ι.app j).app _ (w v) = f.app _ v.2.val :=
    (congrFun (NatTrans.congr_app (z.w (a v)) _) (x v)).trans (e v)
  exact ⟨j,w,good⟩

theorem reconcile {j : J} (h : IsColimit z) (fin : Finite (Cell K)) (f : K ⟶ z.pt)
    (w : Family K (F.obj j)) (good : ∀ v : Cell K, (z.ι.app j).app _ (w v) = f.app _ v.2.val) :
    ∃ l, ∃ b : j ⟶ l, ∀ r, Respects (L := F.obj l) (K := K) (fun v => (F.map b).app _ (w v)) r := by
  let d (r : Rule K) := op ⦋r.2.2.1.val⦌
  let left (r : Rule K) : (F.obj j).obj (d r) := (F.obj j).map r.2.2.2.val.1.op (w r.1)
  let right (r : Rule K) : (F.obj j).obj (d r) := (F.obj j).map r.2.2.2.val.2.op (w r.2.1)
  have ok (r : Rule K) : (z.ι.app j).app _ (left r) = (z.ι.app j).app _ (right r) := by
    let c := r.2.2.2.val.1.op
    let d := r.2.2.2.val.2.op
    refine (congrFun ((z.ι.app j).naturality c) (w r.1)).trans (Eq.trans ?_
      (congrFun ((z.ι.app j).naturality d) (w r.2.1)).symm)
    simp only [types_comp_apply,good]
    exact (congrFun (f.naturality c) _).symm.trans
      ((congrArg (f.app _) r.2.2.2.property).trans (congrFun (f.naturality d) _))
  obtain ⟨l,b,hb⟩ := impose h (finite_rules fin) d (i := j) left right ok
  refine ⟨l,b,fun r => ?_⟩
  exact (congrFun ((F.map b).naturality r.2.2.2.val.1.op) _).symm.trans
    ((hb r).trans (congrFun ((F.map b).naturality r.2.2.2.val.2.op) _))

theorem factor (h : IsColimit z) (fin : Finite (Cell K)) (f : K ⟶ z.pt) :
    ∃ j, ∃ g : K ⟶ F.obj j, g ≫ z.ι.app j = f := by
  obtain ⟨j,w,good⟩ := generators h fin f
  obtain ⟨l,b,hb⟩ := reconcile h fin f w good
  obtain ⟨g,u⟩ := glue (K := K) (L := F.obj l) (fun v => (F.map b).app _ (w v)) hb
  refine ⟨l,g,detect ?_⟩
  intro v
  change (z.ι.app l).app _ (g.app _ v.2.val) = _
  rw [u]
  exact (congrFun (NatTrans.congr_app (z.w b) _) (w v)).trans (good v)

/-- A finite relative lifting problem already solved in the union
is solved with exactly the prescribed restriction after one transition. -/
theorem relative (h : IsColimit z) (a : Finite (Cell K)) (b : Finite (Cell L))
    (d : K ⟶ L) {i : J} (g : K ⟶ F.obj i) (f : L ⟶ z.pt)
    (r : g ≫ z.ι.app i = d ≫ f) :
    ∃ j, ∃ p : i ⟶ j, ∃ w : L ⟶ F.obj j, d ≫ w = g ≫ F.map p ∧ w ≫ z.ι.app j = f := by
  obtain ⟨l,v,hv⟩ := factor h b f
  obtain ⟨m,x,y,_⟩ := IsFilteredOrEmpty.cocone_objs i l
  obtain ⟨j,t,e⟩ := eventual h a (d ≫ v ≫ F.map y) (g ≫ F.map x)
    (by rw [assoc,assoc,assoc,z.w,z.w,hv,r])
  exact ⟨j,x ≫ t,v ≫ F.map y ≫ F.map t,by simpa only [assoc,Functor.map_comp] using e,
    by rw [assoc,assoc,z.w,z.w,hv]⟩

end GLCFoundations.FilteredField.SpaceBridge
