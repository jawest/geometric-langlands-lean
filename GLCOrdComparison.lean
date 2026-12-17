import GLCOrdCovers
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {d : K ⟶ S} {i : Fin (n+3)}

open PathExtension EndpointPath
variable {c : naturals ⟶ S} {e : spine ⟶ S}

/-- An explicit lifting property against arbitrary inclusions, with no
weak equivalence or model structure hypotheses. -/
theorem right_lifting {B : SSet.{u}} {p : E ⟶ S} (hp : Covers p) (i : K ⟶ B) [Mono i] :
    HasLiftingProperty i p := by
  constructor
  intro f g sq
  let A := Subpresheaf.range i
  have inj (t) := (mono_iff_injective (i.app t)).mp
    ((NatTrans.mono_iff_mono_app i).mp inferInstance t)
  let r (t) (x : A.obj t) : K.obj t := x.property.choose
  have er (t) (x : A.obj t) : i.app t (r t x) = x.val := x.property.choose_spec
  let v : Part p g := {
    dom := A
    val := fun {t} z hz => f.app t (r t ⟨z,hz⟩)
    nat := by
      intro t s φ z hz
      rw [← FunctorToTypes.naturality]
      apply congrArg
      apply inj
      rw [er,FunctorToTypes.naturality,er]
    lies := fun _ hz => (congrFun (NatTrans.congr_app sq.w _) _).trans
      (congrArg (g.app _) (er _ ⟨_,hz⟩)) }
  obtain ⟨l,u,h⟩ := v.extend (hp.solves g)
  refine ⟨⟨l,?_,u⟩⟩
  apply NatTrans.ext
  funext t z
  let x : A.obj t := ⟨_,z,rfl⟩
  exact (h t _ x.property).trans (congrArg (f.app t) (inj t (er t x)))

theorem trivial_fibration [SSet.Quasicategory S] (q : inclusion ≫ c = e)
    {B : SSet.{u}} (i : K ⟶ B) [Mono i] :
    HasLiftingProperty i (Cocones.restrict inclusion q) :=
  right_lifting (covers q) i

def proj (B : SSet.{u}) : B ⊗ I ⟶ B where
  app _ z := z.1
  naturality _ _ _ := rfl

/-- A section and a simplicial homotopy from restriction followed by
the section to the identity, constant under restriction. -/
theorem over_base {p : E ⟶ K} (hp : Covers p) :
    ∃ (s : K ⟶ E) (H : E ⊗ I ⟶ E),
      s ≫ p = 𝟙 _ ∧ H ≫ p = proj E ≫ p ∧
      endpoint _ 0 ≫ H = p ≫ s ∧ endpoint _ 1 ≫ H = 𝟙 _ := by
  obtain ⟨s,e⟩ := hp.section_exists
  let a : Fin 2 → (E ⟶ E) := Fin.cases (p ≫ s) (fun _ => 𝟙 _)
  have same (j : Fin 2) : a j ≫ p = endpoint _ j ≫ proj E ≫ p := by
    fin_cases j
    · change (p ≫ s) ≫ p = p
      rw [Category.assoc,e,Category.comp_id]
    rfl
  obtain ⟨H,h,g⟩ := hp.cylinder _ a same
  exact ⟨s,H,e,h,g 0,g 1⟩

theorem comparison [SSet.Quasicategory S] (q : inclusion ≫ c = e) :
    let p := Cocones.restrict inclusion q
    ∃ (s : under e ⟶ under c) (H : under c ⊗ I ⟶ under c),
      s ≫ p = 𝟙 _ ∧ H ≫ p = proj _ ≫ p ∧
      endpoint _ 0 ≫ H = p ≫ s ∧ endpoint _ 1 ≫ H = 𝟙 _ :=
  over_base (covers q)

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
