import GLCTrackBatch

/-! Descend a full boundary and a prescribed filling problem to a common index. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.Batch
open scoped Classical
open CoherentNerve.Cocones.Assembly
variable {J : Type u} [SmallCategory J] [IsFiltered J] [Small.{v} J]
  {F G : J ⥤ SSet.{v}} {z : Cocone F} {n : ℕ} {i : J}

theorem shell (h : IsColimit z) (w : Shell z.pt n) (i : J) :
    ∃ j, ∃ _ : i ⟶ j, ∃ v : Shell (F.obj j) n,
      ∀ r, (z.ι.app j).app _ (v.face r) = w.face r := by
  obtain ⟨j,p,y,e⟩ := represent h w.face i
  cases n with
  | zero => exact ⟨j,p,⟨y,trivial⟩,e⟩
  | succ n =>
    let Idx := {a : Fin (n+2) × Fin (n+2) // a.1 ≤ a.2}
    let l : Idx → (F.obj j) _⦋n⦌ := fun a => (F.obj j).δ a.val.1 (y a.val.2.succ)
    let r : Idx → (F.obj j) _⦋n⦌ := fun a => (F.obj j).δ a.val.2 (y a.val.1.castSucc)
    have d : ∀ a, (z.ι.app j).app _ (l a) = (z.ι.app j).app _ (r a) := by
      rintro ⟨⟨x,x'⟩,le⟩
      refine (congrFun ((z.ι.app j).naturality (SimplexCategory.δ x).op) _).trans ?_
      refine Eq.trans ?_ (congrFun ((z.ι.app j).naturality (SimplexCategory.δ x').op) _).symm
      change z.pt.δ x ((z.ι.app j).app _ (y x'.succ)) =
        z.pt.δ x' ((z.ι.app j).app _ (y x.castSucc))
      rw [e,e]
      exact w.compat x x' le
    obtain ⟨k,q,b⟩ := impose h l r d
    refine ⟨k,p ≫ q,⟨fun t => (F.map q).app _ (y t),?_⟩,
      fun t => (congrFun (NatTrans.congr_app (z.w q) _) _).trans (e t)⟩
    intro x x' le
    exact (congrFun ((F.map q).naturality (SimplexCategory.δ x).op) _).symm.trans
      ((b ⟨(x,x'),le⟩).trans (congrFun ((F.map q).naturality (SimplexCategory.δ x').op) _))

variable {z' : Cocone G} (a : F ⟶ G) (p : z.pt ⟶ z'.pt)
   (e : ∀ j, z.ι.app j ≫ p = a.app j ≫ z'.ι.app j)

include e in
theorem refine_shell (h : IsColimit z) (h' : IsColimit z') (w : Shell z.pt n)
    (y : z'.pt _⦋n+1⦌) (m : (w.map p).Matches y) :
    ∃ j, ∃ v : Shell (F.obj j) n, ∃ t : (G.obj j) _⦋n+1⦌,
      (∀ r, (z.ι.app j).app _ (v.face r) = w.face r) ∧
      (z'.ι.app j).app _ t = y ∧ (v.map (a.app j)).Matches t := by
  obtain ⟨i,x,rfl⟩ : ∃ i, ∃ x : (G.obj i) _⦋n+1⦌, (z'.ι.app i).app _ x = y :=
    Types.jointly_surjective_of_isColimit (ev h' _) y
  obtain ⟨j,f,v,d⟩ := shell h w i
  let b := (G.map f).app _ x
  have hb : (z'.ι.app j).app _ b = (z'.ι.app i).app _ x :=
    congrFun (NatTrans.congr_app (z'.w f) _) x
  have match' (r : Fin (n+2)) :
      (z'.ι.app j).app _ ((G.obj j).δ r b) =
        (z'.ι.app j).app _ (((a.app j).app _ (v.face r))) := by
    refine (congrFun ((z'.ι.app j).naturality (SimplexCategory.δ r).op) b).trans ?_
    refine Eq.trans ?_ (congrFun (NatTrans.congr_app (e j) _) (v.face r))
    change z'.pt.δ r ((z'.ι.app j).app _ b) = p.app _ ((z.ι.app j).app _ (v.face r))
    rw [hb,d]
    exact m r
  obtain ⟨k,q,eq⟩ := impose h' (n:=n) (i:=j) (fun r => (G.obj j).δ r b)
    (fun r => (a.app j).app _ (v.face r)) match'
  refine ⟨k,v.map (F.map q),(G.map q).app _ b,
    fun r => (congrFun (NatTrans.congr_app (z.w q) _) _).trans (d r),
    (congrFun (NatTrans.congr_app (z'.w q) _) _).trans hb,?_⟩
  intro r
  exact (congrFun ((G.map q).naturality (SimplexCategory.δ r).op) _).symm.trans
    ((eq r).trans (congrFun (NatTrans.congr_app (a.naturality q) _) (v.face r)).symm)

end GLCFoundations.FilteredField.Batch
