import GLCWindowGlueCocone
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable [SSet.Quasicategory K] (h : coneCondition K) (d : K ⟶ S)

theorem read_glue (x : Family d n) :
    (read d).app (op ⦋n⦌) (Family.glue h x) = x := by
  apply System.Section.ext
  funext i
  apply ConeData.ext
  · exact Family.tip_eq h x (origin h) i
  apply NatTrans.ext
  funext t a
  exact Family.cell_eq h x i a.property

theorem glue_read (x : ConeData d n) :
    Family.glue h ((read d).app (op ⦋n⦌) x) = x := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t a
  obtain ⟨i,p⟩ := Neighborhood.covers h t a
  exact Family.cell_eq h ((read d).app (op ⦋n⦌) x) i p

include h in
theorem bijective (t) : Function.Bijective ((read d).app t) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨Family.glue h,glue_read h d (n:=t.unop.len),read_glue h d (n:=t.unop.len)⟩

/-- Full join cocones, with all parameter operators and no separately
selected local colimits. -/
def comparison : under d ≅ (localCones d).sections :=
  NatIso.ofComponents (fun t => Equiv.toIso
    (show (under d).obj t ≃ (localCones d).sections.obj t from
      ⟨(read d).app t,Family.glue h,glue_read h d,read_glue h d⟩)) (fun _ => rfl)

theorem projection (i : Window K) :
    (comparison h d).hom ≫ (localCones d).proj i = view d i.val := rfl

theorem tip (i : Window K) :
    (comparison h d).inv ≫ target d =
    (localCones d).proj i ≫ target (i.val.ι ≫ d) := by
  rw [← cancel_epi (comparison h d).hom,Iso.hom_inv_id_assoc,← assoc,projection]
  rfl

include h in
theorem detect {x y : ConeData d n}
    (e : ∀ i : Window K, (view d i.val).app _ x = (view d i.val).app _ y) : x = y :=
  (bijective h d (op ⦋n⦌)).1 (System.Section.ext (funext e))

include h in
theorem limit (f : ∀ i : Window K, P ⟶ under (i.val.ι ≫ d))
    (e : ∀ {i j : Window K} (a : i ≤ j), f j ≫ (localCones d).res a = f i) :
    ∃! g : P ⟶ under d, ∀ i : Window K, g ≫ view d i.val = f i :=
  (localCones d).unique (read d) (bijective h d) f e

omit [SSet.Quasicategory K] in
/-- Compatibility with testing by any simplicial map, in particular
mapping from a perfect source. -/
def test (p : S ⟶ Y) : (localCones d).sections ⟶ (localCones (d ≫ p)).sections :=
  (localCones (d ≫ p)).pack (fun i => (localCones d).proj i ≫ Spaces.push p _) (by
    intro i j e
    apply NatTrans.ext
    funext t x
    exact congrArg ((Spaces.push p (i.val.ι ≫ d)).app t) (x.agree e))

theorem test_glue (p : S ⟶ Y) :
    test d p ≫ (comparison h (d ≫ p)).inv = (comparison h d).inv ≫ Spaces.push p d := by
  rw [← cancel_epi (comparison h d).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (comparison h (d ≫ p)).hom,assoc,assoc,Iso.inv_hom_id,comp_id]
  rfl

end GLCFoundations.WindowGlue
