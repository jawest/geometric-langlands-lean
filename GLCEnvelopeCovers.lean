import GLCEnvelopeWall
import GLCEnvelopeCylinder
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open FieldStages.Weights.Telescope.Ordinal
open SimplicialModule.Boundary
variable {n m : ℕ} {S K L E : SSet.{u}} {d : K ⟶ S}
open CoherentNerve.Span (reverse turn turn_turn turn_comp clock)
open Reflection (turn_face reverse_face)
open EndpointPath (I)
variable (R : Conditions K S m) (y : S _⦋m⦌)

theorem right (hR : Starts R) : AfterFirst (R.forget y) := by
  intro n i hi w x h
  let v := w.map (R.select y)
  have e (j : Kept i) : K.δ j.val x = (w.face j).val.1 := h j
  have a (j : Kept i) : R.fits (K.δ j.val x) (v.face j) := by
    rw [e]
    exact (w.face j).property.1
  have lift : ∀ {l : ℕ} {j : Fin (l+2)}, 0 < j → ∀ (u : Horn (mixed S m) j) (z : K _⦋l+1⦌),
      (∀ b : Kept j, R.fits (K.δ b.val z) (u.face b)) → ∃ t, u.Matches t ∧ R.fits z t := by
    intro l
    cases l with
    | zero => exact hR
    | succ l => exact R.fill
  obtain ⟨z,hz,f⟩ := lift hi v x a
  let j : Kept i := ⟨0,hi.ne⟩
  have u : (Cocones.apex S m).app _ z = y := by
    refine (FunctorToTypes.naturality _ _ (Cocones.apex S m) (SimplexCategory.δ j.val).op z).symm.trans ?_
    exact (congrArg ((Cocones.apex S m).app _) (hz j)).trans (w.face j).property.2
  exact ⟨⟨(x,z),f,u⟩,fun k => Subtype.ext (Prod.ext (e k) (hz k)),rfl⟩

theorem extend {f : L ⟶ K} (c : Closure f) (Q : Conditions K S m) (hQ : Starts Q) (a : L ⟶ mixed S m)
    (ha : a ≫ Cocones.apex S m = fixed _ y)
    (h : ∀ t z, Q.fits (f.app t z) (a.app t z)) :
    ∃ g : K ⟶ mixed S m, f ≫ g = a ∧
      g ≫ Cocones.apex S m = fixed _ y ∧ ∀ t z, Q.fits z (g.app t z) := by
  let g : L ⟶ (Q.choices y : SSet) := {
    app t z := ⟨(f.app t z,a.app t z),h _ _,congrFun (NatTrans.congr_app ha _) z⟩
    naturality := by
      intro r s φ
      funext z
      exact Subtype.ext (Prod.ext (congrFun (f.naturality φ) z)
        (congrFun (a.naturality φ) z)) }
  obtain ⟨l,u,v⟩ := sections c (right Q y hQ) g rfl
  refine ⟨l ≫ Q.select y,?_,?_,?_⟩
  · rw [← Category.assoc,u];rfl
  · apply NatTrans.ext
    funext t z
    exact (l.app t z).property.2
  intro t z
  have e : (l.app t z).val.1 = z := congrFun (NatTrans.congr_app v _) z
  have g := (l.app t z).property.1
  rw [e] at g
  exact g

theorem base_from_face (g : K ⟶ mixed S (m+1)) (c : K ⟶ S)
    (w : Shell (under c) m)
    (h : ∀ j, g ≫ reindex S (SimplexCategory.δ j) = (w.face j).cells) :
    g ≫ Cocones.diagram S (m+1) = c := by
  have u : reindex S (SimplexCategory.δ (0 : Fin (m+2))) ≫
      Cocones.diagram S m = Cocones.diagram S (m+1) := by
    apply NatTrans.ext
    funext t
    change S.map (both (𝟙 ⦋t.unop.len⦌) (SimplexCategory.δ 0)).op ≫ S.map (front _ m).op =
      S.map (front _ (m+1)).op
    rw [← Functor.map_comp,← op_comp,front_both,Category.id_comp]
  rw [← u,← Category.assoc,h]
  exact (w.face 0).base

/-- Restriction of full cocone spaces has the right lifting property
against every simplicial boundary, with the prescribed parameter tip. -/
theorem covers [SSet.Quasicategory S] {c : K ⟶ S} {e : L ⟶ S} {f : L ⟶ K} (C : Closure f)
    (q : f ≫ c = e) : Covers (Cocones.restrict f q) := by
  constructor
  · intro x
    obtain ⟨g,u,v,h⟩ := Envelope.extend x.tip C (vertexConditions c) (vertexEdge c) x.cells x.tail
      (fun t z => (congrFun (NatTrans.congr_app x.base t) z).trans
        (congrFun (NatTrans.congr_app q.symm t) z))
    have b : g ≫ Cocones.diagram S 0 = c := by
      apply NatTrans.ext
      funext t z
      exact h t z
    refine ⟨⟨x.tip,g,b,v⟩,?_⟩
    apply ConeData.ext
    · rfl
    exact u
  intro m w y hy
  have j (t) (x : L.obj t) : (shellConditions w).fits (f.app t x) (y.cells.app t x) :=
    fun k => congrFun (NatTrans.congr_app (congrArg ConeData.cells (hy k)) t) x
  obtain ⟨g,u,v,h⟩ := Envelope.extend y.tip C (shellConditions w) (shellEdge w) y.cells y.tail j
  have e (k) : g ≫ reindex S (SimplexCategory.δ k) = (w.face k).cells := by
    apply NatTrans.ext
    funext t z
    exact h t z k
  refine ⟨⟨y.tip,g,base_from_face g c w e,v⟩,?_,?_⟩
  · intro k
    apply ConeData.ext
    · have a := congrArg ConeData.tip (hy k)
      exact a
    exact e k
  apply ConeData.ext
  · rfl
  exact u


theorem initial_iff [SSet.Quasicategory S] {e : L ⟶ S} {f : L ⟶ K} (C : Closure f)
    (q : f ≫ d = e) (x : (under d) _⦋0⦌) :
    IsColimitVertex d x ↔ IsColimitVertex e ((Cocones.restrict f q).app _ x) := by
  have h := Envelope.covers C q
  constructor
  · intro a
    refine ⟨under_quasi _,fun y => ?_⟩
    obtain ⟨z,rfl⟩ := h.point y
    exact (h.right x z).down (a.2 z)
  intro a
  exact ⟨under_quasi _,fun y => (h.right x y).up (a.2 _)⟩
end GLCFoundations.FiniteSubcomplex.Envelope
