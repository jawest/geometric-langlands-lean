import GLCApexSplitLabel
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexSplit
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open FieldStages (model)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}
variable {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}

open SpaceBridge (Cell Rule Family Respects glue detect evalColimit)
variable {I : Type u} [Preorder I] [IsFiltered I] {P L : SSet.{u}}
  {F : I ⥤ SSet.{u}} {z : Cocone F} (bnd : Bounds I)

theorem count_rules (h : Countable (Cell P)) : Countable (Rule P) := by
  haveI (a b : ℕ) : Finite (⦋a⦌ ⟶ ⦋b⦌) := by
    apply Finite.of_injective (fun f : ⦋a⦌ ⟶ ⦋b⦌ => (f.toOrderHom : Fin (a+1) → Fin (b+1)))
    exact fun f g e => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ e)
  unfold Rule
  infer_instance


include bnd

theorem impose (h : IsColimit z) {R : Type u} (_fin : Countable R)
    (d : R → SimplexCategoryᵒᵖ) {i : I} (x y : ∀ r, (F.obj i).obj (d r))
    (e : ∀ r, (z.ι.app i).app _ (x r) = (z.ι.app i).app _ (y r)) :
    ∃ l, ∃ g : i ⟶ l, ∀ r, (F.map g).app _ (x r) = (F.map g).app _ (y r) := by
  have lifts (r : R) : ∃ l, ∃ p : i ⟶ l, (F.map p).app _ (x r) = (F.map p).app _ (y r) :=
    (Types.FilteredColimit.isColimit_eq_iff' (evalColimit h (d r))
      (i := i) (x r) (y r)).mp (e r)
  choose j p q using lifts
  obtain ⟨l,g⟩ := bnd (fun s : Option R => s.elim i j)
  let f : i ⟶ l := homOfLE (g none)
  refine ⟨l,f,fun r => ?_⟩
  let a : j r ⟶ l := homOfLE (g (some r))
  rw [show f = p r ≫ a from Subsingleton.elim _ _,Functor.map_comp,NatTrans.comp_app,
    types_comp_apply,types_comp_apply,q]

theorem eventual (h : IsColimit z) (fin : Countable (Cell P)) {i : I}
    (f g : P ⟶ F.obj i) (e : f ≫ z.ι.app i = g ≫ z.ι.app i) :
    ∃ j, ∃ p : i ⟶ j, f ≫ F.map p = g ≫ F.map p := by
  obtain ⟨j,p,u⟩ := impose bnd h fin (fun r => op ⦋r.1⦌)
    (fun r => f.app _ r.2.val) (fun r => g.app _ r.2.val)
    (fun r => congrFun (NatTrans.congr_app e _) r.2.val)
  exact ⟨j,p,detect u⟩


omit [IsFiltered I] in
theorem generators (h : IsColimit z) (fin : Countable (Cell P)) (f : P ⟶ z.pt) :
    ∃ j, ∃ w : Family P (F.obj j), ∀ v : Cell P, (z.ι.app j).app _ (w v) = f.app _ v.2.val := by
  have lift (a : Cell P) : ∃ i, ∃ x : (F.obj i) _⦋a.1⦌, (z.ι.app i).app _ x = f.app _ a.2.val :=
    Types.jointly_surjective_of_isColimit (evalColimit h (op ⦋a.1⦌)) (f.app _ a.2.val)
  choose i x e using lift
  obtain ⟨j,p⟩ := bnd i
  let a (v : Cell P) : i v ⟶ j := homOfLE (p v)
  let w : Family P (F.obj j) := fun v => (F.map (a v)).app _ (x v)
  have good (v : Cell P) : (z.ι.app j).app _ (w v) = f.app _ v.2.val :=
    (congrFun (NatTrans.congr_app (z.w (a v)) _) (x v)).trans (e v)
  exact ⟨j,w,good⟩

theorem reconcile {j : I} (h : IsColimit z) (fin : Countable (Cell P)) (f : P ⟶ z.pt)
    (w : Family P (F.obj j)) (good : ∀ v : Cell P, (z.ι.app j).app _ (w v) = f.app _ v.2.val) :
    ∃ l, ∃ b : j ⟶ l, ∀ r, Respects (L := F.obj l) (K := P) (fun v => (F.map b).app _ (w v)) r := by
  let d (r : Rule P) := op ⦋r.2.2.1.val⦌
  let left (r : Rule P) : (F.obj j).obj (d r) := (F.obj j).map r.2.2.2.val.1.op (w r.1)
  let right (r : Rule P) : (F.obj j).obj (d r) := (F.obj j).map r.2.2.2.val.2.op (w r.2.1)
  have ok (r : Rule P) : (z.ι.app j).app _ (left r) = (z.ι.app j).app _ (right r) := by
    let c := r.2.2.2.val.1.op
    let d := r.2.2.2.val.2.op
    refine (congrFun ((z.ι.app j).naturality c) (w r.1)).trans (Eq.trans ?_
      (congrFun ((z.ι.app j).naturality d) (w r.2.1)).symm)
    simp only [types_comp_apply,good]
    exact (congrFun (f.naturality c) _).symm.trans
      ((congrArg (f.app _) r.2.2.2.property).trans (congrFun (f.naturality d) _))
  obtain ⟨l,b,hb⟩ := impose bnd h (count_rules fin) d (i := j) left right ok
  refine ⟨l,b,fun r => ?_⟩
  exact (congrFun ((F.map b).naturality r.2.2.2.val.1.op) _).symm.trans
    ((hb r).trans (congrFun ((F.map b).naturality r.2.2.2.val.2.op) _))

theorem factor (h : IsColimit z) (fin : Countable (Cell P)) (f : P ⟶ z.pt) :
    ∃ j, ∃ g : P ⟶ F.obj j, g ≫ z.ι.app j = f := by
  obtain ⟨j,w,good⟩ := generators bnd h fin f
  obtain ⟨l,b,hb⟩ := reconcile bnd h fin f w good
  obtain ⟨g,u⟩ := glue (K := P) (L := F.obj l) (fun v => (F.map b).app _ (w v)) hb
  refine ⟨l,g,detect ?_⟩
  intro v
  change (z.ι.app l).app _ (g.app _ v.2.val) = _
  rw [u]
  exact (congrFun (NatTrans.congr_app (z.w b) _) (w v)).trans (good v)

/-- A countable relative lifting problem already solved in the union
is solved with exactly the prescribed restriction after one transition. -/
theorem relative (h : IsColimit z) (a : Countable (Cell P)) (b : Countable (Cell L))
    (d : P ⟶ L) {i : I} (g : P ⟶ F.obj i) (f : L ⟶ z.pt)
    (r : g ≫ z.ι.app i = d ≫ f) :
    ∃ j, ∃ p : i ⟶ j, ∃ w : L ⟶ F.obj j, d ≫ w = g ≫ F.map p ∧ w ≫ z.ι.app j = f := by
  obtain ⟨l,v,hv⟩ := factor bnd h b f
  obtain ⟨m,x,y,_⟩ := IsFilteredOrEmpty.cocone_objs i l
  obtain ⟨j,t,e⟩ := eventual bnd h a (d ≫ v ≫ F.map y) (g ≫ F.map x)
    (by rw [assoc,assoc,assoc,z.w,z.w,hv,r])
  exact ⟨j,x ≫ t,v ≫ F.map y ≫ F.map t,by simpa only [assoc,Functor.map_comp] using e,
    by rw [assoc,assoc,z.w,z.w,hv]⟩

end GLCFoundations.ApexSplit
