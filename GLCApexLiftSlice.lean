import GLCApexLiftNatural

/-! # Adjoin all stages to a simplex starting at the split representative -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
variable (d : StringOf X p) (a : (ambient k) _⦋n⦌)
  (h : a.obj (pt (first n)) = model X)
  {i i' : V.{u} p} {j j' : V.{u} n}

abbrev full := under (strictStages X)
abbrev root : (full X) _⦋0⦌ := (canonical X).val
abbrev proj := target (strictStages X)

theorem pull_self : pull a (𝟙 ⦋n⦌) = a := by
  rw [pull,op_id,FunctorToTypes.map_id_apply]

theorem same {b : (ambient k) _⦋n⦌} (e : b = a) (g : obj b (first n) = model X) :
    realize X d b g = realize X d a h := by subst b; rfl

theorem splice_nat (f : ⦋q⦌ ⟶ ⦋p⦌) :
    realize X (res X d f) a h = (ambient k).map (both f (𝟙 _)).op (realize X d a h) :=
  (same X (res X d f) a h (pull_self a) _).symm.trans (realize_map X d a h f _ rfl)

def splice (h : obj a (first n) = model X) : (full X) _⦋n⦌ where
  tip := a
  cells := {
    app t x := Transport.realize X (p := t.unop.len) x.down a h
    naturality := by
      intro s t θ
      funext x
      exact splice_nat X (p := s.unop.len) x.down a h (arr θ.unop) }
  base := by
    apply NatTrans.ext
    funext t x
    exact front_eq X (p := t.unop.len) x.down a h
  tail := by
    apply NatTrans.ext
    funext t x
    exact back_eq X (p := t.unop.len) x.down a h

theorem lift_map (g : ⦋m⦌ ⟶ ⦋n⦌) (e : act g (first.{u} m) = first n) :
    (full X).map g.op (splice X a h) = splice X (pull a g) (start X a g e h) := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t x
  have v := realize_map X (p := t.unop.len) x.down a h (𝟙 _) g e
  unfold res at v
  rw [op_id,FunctorToTypes.map_id_apply] at v
  exact v.symm

theorem lift_root : splice X (point (model X)) rfl = root X := by
  let v : (fiber (model X) X) _⦋0⦌ := ⟨splice X (point (model X)) rfl,
    simplicialNerveVertices.injective rfl⟩
  suffices e : v = canonical X from congrArg Subtype.val e
  apply Sweep.ext
  intro p d i j t b
  change Right.move (labL X d (point (model X)) i) (labR X d (point (model X)) j)
    ((grid X d (point (model X)) rfl _ _).app t b) = _
  rw [gridCross,cancel_move]
  refine Eq.trans ?_ (cone_paths (model X) X (𝟙 _) d b).symm
  rw [Category.comp_id]
  exact congrFun (NatTrans.congr_app (e_comp_id SSet (stage X d i) (model X)) t)
    ((eHomEquiv SSet (Mapping.inc X (atStage X d i))).app t PUnit.unit)

end GLCFoundations.FieldStages.Weights.Transport
