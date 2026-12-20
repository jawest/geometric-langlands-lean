import GLCDirectFinalSect

/- Adapt the join boundary argument of GLCEnvelopeCovers. Here extension
   of sections is obtained by descent over principal regions. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.DirectFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open EndpointPath (I hold)
open PathExtension (endpoint)
open FiniteSubcomplex.Envelope
open FilteredField
variable {K S T E : SSet.{u+1}} {A : T.Subcomplex} {B U V W : K.Subcomplex}
  {p : E ⟶ K} {t s : SimplexCategoryᵒᵖ}

open CoherentNerve.Cocones.Lifting
open FieldStages.Weights.Telescope.Ordinal
open SimplicialModule.Boundary
variable {L : SSet.{u+1}} {d : K ⟶ S} {m : ℕ}

def FinalSections (f : L ⟶ K) : Prop :=
  ∀ {E : SSet.{u+1}} {p : E ⟶ K}, AfterFirst p → ∀ a : L ⟶ E, a ≫ p = f →
    ∃ b : K ⟶ E, f ≫ b = a ∧ b ≫ p = 𝟙 _

theorem liftMixed (y : S _⦋m⦌) {f : L ⟶ K} (c : FinalSections f) (Q : Conditions K S m) (hQ : Starts Q) (a : L ⟶ mixed S m)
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
  obtain ⟨l,u,v⟩ := c (FiniteSubcomplex.Envelope.right Q y hQ) g rfl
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

/-- Restriction of full cocone spaces has the right lifting property
against every simplicial boundary, with the prescribed parameter tip. -/
theorem coversOfSections [SSet.Quasicategory S] {c : K ⟶ S} {e : L ⟶ S} {f : L ⟶ K} (C : FinalSections f)
    (q : f ≫ c = e) : Covers (Cocones.restrict f q) := by
  constructor
  · intro x
    obtain ⟨g,u,v,h⟩ := liftMixed x.tip C (vertexConditions c) (vertexEdge c) x.cells x.tail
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
  obtain ⟨g,u,v,h⟩ := liftMixed y.tip C (shellConditions w) (shellEdge w) y.cells y.tail j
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


theorem detectSections [SSet.Quasicategory S] {e : L ⟶ S} {f : L ⟶ K} (C : FinalSections f)
    (q : f ≫ d = e) (x : (under d) _⦋0⦌) :
    IsColimitVertex d x ↔ IsColimitVertex e ((Cocones.restrict f q).app _ x) := by
  have h := coversOfSections C q
  constructor
  · intro a
    refine ⟨under_quasi _,fun y => ?_⟩
    obtain ⟨z,rfl⟩ := h.point y
    exact (h.right x z).down (a.2 z)
  intro a
  exact ⟨under_quasi _,fun y => (h.right x y).up (a.2 _)⟩

end GLCFoundations.DirectFinal
