import GLCUnionTower
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (T : Tower K) (d : K ⟶ S)

theorem read_glue (x : Family T d n) : (T.read d).app (op ⦋n⦌) x.glue = x := by
  apply Family.ext
  funext i
  apply ConeData.ext
  · exact (x.tip_eq i).symm
  apply NatTrans.ext
  funext t a
  exact x.cell_eq a.property

theorem glue_read (x : ConeData d n) : ((T.read d).app (op ⦋n⦌) x).glue = x := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t a
  obtain ⟨i,p⟩ := T.exhaust t a
  exact ((T.read d).app (op ⦋n⦌) x).cell_eq p

/-- Full cocones, with every parameter simplex, are the strict inverse limit. -/
def comparison : under d ≅ T.families d :=
  NatIso.ofComponents (fun t => Equiv.toIso
    (show (under d).obj t ≃ (T.families d).obj t from
      ⟨(T.read d).app t,Family.glue,T.glue_read d,T.read_glue d⟩)) (fun _ => rfl)

def project (i : ℕ) : T.families d ⟶ T.U d i where
  app _ x := x.atStage i
  naturality _ _ _ := rfl

theorem comparison_view (i : ℕ) :
    (T.comparison d).hom ≫ T.project d i = T.view d i := rfl

theorem detection {x y : ConeData d n}
    (h : ∀ i, (T.view d i).app _ x = (T.view d i).app _ y) : x = y :=
  (T.glue_read d x).symm.trans ((congrArg Family.glue
    (Family.ext (funext h))).trans (T.glue_read d y))

theorem limit (f : ∀ i, X ⟶ T.U d i) (h : ∀ i, f (i+1) ≫ T.step d i = f i) :
    ∃! g : X ⟶ under d, ∀ i, g ≫ T.view d i = f i := by
  let b : X ⟶ T.families d := {
    app t x := ⟨fun i => (f i).app _ x,fun i => congrFun (NatTrans.congr_app (h i) t) x⟩
    naturality _ _ θ := by
      funext x
      exact Family.ext (funext fun i => congrFun ((f i).naturality θ) x) }
  have e (i) : (b ≫ (T.comparison d).inv) ≫ T.view d i = f i := by
    rw [← comparison_view,Category.assoc,Iso.inv_hom_id_assoc]
    rfl
  refine ⟨_,e,fun g hg => ?_⟩
  apply NatTrans.ext
  funext t x
  exact T.detection d (n := t.unop.len) fun i =>
    congrFun (NatTrans.congr_app ((hg i).trans (e i).symm) t) x

theorem natural (R : Tower X) (a : X ⟶ K)
    (b : ∀ i, (R.dom i : SSet) ⟶ (T.dom i : SSet))
    (h : ∀ i, b i ≫ (T.dom i).ι = (R.dom i).ι ≫ a) (i : ℕ) :
    restrict a (d := d) rfl ≫ (R.comparison (a ≫ d)).hom ≫ R.project (a ≫ d) i =
      (T.comparison d).hom ≫ T.project d i ≫
        restrict (b i) (show b i ≫ T.part d i = R.part (a ≫ d) i by
          rw [part,← Category.assoc,h,Category.assoc]) := by
  apply NatTrans.ext
  funext t x
  apply ConeData.ext
  · rfl
  change (R.dom i).ι ≫ a ≫ x.cells = b i ≫ (T.dom i).ι ≫ x.cells
  rw [← Category.assoc,← Category.assoc,h]

end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
