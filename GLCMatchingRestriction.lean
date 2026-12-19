import GLCMatchingRelative
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

open FieldStages.Weights.Telescope.Ordinal (Conditions vertexConditions shellConditions)
open Assembly (Covers)

/- Adapt the two mixed-cell arguments in GLCEnvelopeCovers to relative
sweeps. No retraction of the larger indexing shape is required. -/
variable (y : S _⦋m⦌)

theorem mixed_section {f : L ⟶ K} [Mono f] {v : EndCap (𝟙 K)} (c : Preserved v f) (Q : Conditions K S m) (hQ : Starts Q) (a : L ⟶ mixed S m)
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
  obtain ⟨l,u,v⟩ := sections c (FiniteSubcomplex.Envelope.right Q y hQ) g rfl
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
theorem restriction [SSet.Quasicategory S] {c : K ⟶ S} {e : L ⟶ S} {f : L ⟶ K} [Mono f]
    {v : EndCap (𝟙 K)} (C : Preserved v f)
    (q : f ≫ c = e) : Covers (Cocones.restrict f q) := by
  constructor
  · intro x
    obtain ⟨g,u,v,h⟩ := mixed_section x.tip C (vertexConditions c) (vertexEdge c) x.cells x.tail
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
  obtain ⟨g,u,v,h⟩ := mixed_section y.tip C (shellConditions w) (shellEdge w) y.cells y.tail j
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


end GLCFoundations.FilteredField.Matching
