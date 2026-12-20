import GLCRightExactPaths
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


variable [IsFiltered J]

theorem simultaneous (h : IsColimit c) {E : Type u} [Finite E] {B : E → SSet.{u}}
    (fin : ∀ a, Finite (Cell (B a))) {r : J}
    (f g : ∀ a, B a ⟶ F.obj r)
    (e : ∀ a, f a ≫ c.ι.app r = g a ≫ c.ι.app r) :
    ∃ l, ∃ p : r ⟶ l, ∀ a, f a ≫ F.map p = g a ≫ F.map p := by
  letI : ∀ a, Finite (Cell (B a)) := fin
  let R := Σ a, Cell (B a)
  haveI : Finite R := by unfold R;infer_instance
  obtain ⟨l,p,t⟩ := SpaceBridge.impose h (inferInstance : Finite R) (fun z => op ⦋z.2.1⦌)
    (fun z => (f z.1).app _ z.2.2.val) (fun z => (g z.1).app _ z.2.2.val)
    (fun z => congrFun (NatTrans.congr_app (e z.1) _) z.2.2.val)
  exact ⟨l,p,fun a => SpaceBridge.detect (fun z => t ⟨a,z⟩)⟩

abbrev wall (p : V.{u} n × V n) := paths (old p.1) (old p.2) ⊗ Right.leg p.2
abbrev weld (p : V.{u} n × V n) : wall p ⟶ Right.leg p.1 :=
  sHomComp (pt (old p.1)) (pt (old p.2)) (pt (endPt n))

def tailMap (p : V.{u} n × V n) : wall p ⟶ Right.leg p.2 where
  app _ z := z.2
  naturality _ _ _ := rfl

theorem lift_family (h : IsColimit c) (z : Right.Family c.pt n) :
    ∃ r, ∃ w : Right.Family (F.obj r) n, (flagsMap (c.ι.app r)).app (op ⦋n⦌) w = z := by
  choose j u t using fun i => factor h (finite_leg i) (z.maps i)
  obtain ⟨r,a⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let b (i) : j i ⟶ r := (a (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)).some
  let x (i) := u i ≫ F.map (b i)
  have hx (i) : x i ≫ c.ι.app r = z.maps i := by unfold x;rw [assoc,c.w,t]
  have e (p : V.{u} n × V n) :
      (weld p ≫ x p.1) ≫ c.ι.app r = (tailMap p ≫ x p.2) ≫ c.ι.app r := by
    rw [assoc,assoc (tailMap p),hx,hx]
    apply NatTrans.ext
    funext s y
    exact z.prepend _ _ _ y.1 y.2
  obtain ⟨l,g,w⟩ := simultaneous h (B:=wall) (r:=r)
    (fun p => smallProduct (finite_paths _ _) (finite_leg _)) _ _ e
  let y : Right.Family (F.obj l) n := {
    maps := fun i => x i ≫ F.map g
    prepend := fun i j s a b => congrFun (NatTrans.congr_app (w (i,j)) s) (a,b) }
  refine ⟨l,y,Right.Family.ext ?_⟩
  funext i
  change (x i ≫ F.map g) ≫ c.ι.app l = _
  rw [assoc,c.w,hx]

theorem agree (h : IsColimit c) {r : J} (x y : Right.Family (F.obj r) n)
    (e : (flagsMap (c.ι.app r)).app (op ⦋n⦌) x = (flagsMap (c.ι.app r)).app (op ⦋n⦌) y) :
    ∃ l, ∃ p : r ⟶ l, (flagsMap (F.map p)).app (op ⦋n⦌) x =
      (flagsMap (F.map p)).app (op ⦋n⦌) y := by
  obtain ⟨l,p,w⟩ := simultaneous h finite_leg x.maps y.maps
    (fun i => congrArg (fun z : Right.Family c.pt n => z.maps i) e)
  exact ⟨l,p,Right.Family.ext (funext w)⟩

end GLCFoundations.RightExact
