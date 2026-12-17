import GLCIdemRestriction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}

open MonoidalCategory PathExtension EndpointPath
open Spaces (maps)
open Spaces.Straight (vary vary_end EquivMap)

abbrev Comma := StructuredArrow Shape.star index
abbrev weight := SSet.uliftFunctor.{u}.obj (nerve Comma)

theorem thin {a b : Comma} (f g : a ⟶ b) : f = g :=
  StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

variable {t : SimplexCategoryᵒᵖ} {G : Comma ⥤ Comma}

def slide (a : G ⟶ later) (q : (nerve Comma).obj t) (τ : I.{u}.obj t) :
    (nerve Comma).obj t where
  obj i := if τ.down.toOrderHom i = 0 then G.obj (q.obj i) else later.obj (q.obj i)
  map {i j} f := by
    by_cases hj : τ.down.toOrderHom j = 0
    · have hi := le_antisymm ((τ.down.toOrderHom.monotone (leOfHom f)).trans hj.le) (Fin.zero_le _)
      simp only [if_pos hi,if_pos hj]
      exact G.map (q.map f)
    rw [if_neg hj]
    split
    · exact a.app _ ≫ later.map (q.map f)
    exact later.map (q.map f)
  map_id _ := thin _ _
  map_comp _ _ := thin _ _

def move (a : G ⟶ later) : weight.{u} ⊗ I ⟶ weight.{u} where
  app _ z := ULift.up (slide a z.1.down z.2)
  naturality := fun _ _ _ => funext fun _ =>
    ULift.ext _ _ (ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin _ _))

abbrev shifted := SSet.uliftFunctor.{u}.map (nerveMap later)
abbrev point : 𝟙_ SSet.{u} ⟶ weight.{u} where
  app _ _ := ULift.up ((Functor.const _).obj (marked 0))
  naturality _ _ _ := rfl
abbrev collapse : weight.{u} ⟶ 𝟙_ SSet.{u} := ChosenFiniteProducts.toUnit _

theorem comma_contraction :
    Spaces.Straight.Hom (𝟙 weight.{u}) shifted ∧
    Spaces.Straight.Hom (collapse.{u} ≫ point) shifted := by
  refine ⟨⟨move advanceComma,?_,?_⟩,⟨move fromBase,?_,?_⟩⟩
  all_goals
    apply NatTrans.ext
    funext t z
    apply ULift.ext
    exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin _ _)

theorem act_on_maps {B T : SSet.{u}} {f g : B ⟶ B} (e : Spaces.Straight.Hom f g) :
    Spaces.Straight.Hom (Spaces.restrict f T) (Spaces.restrict g T) := by
  obtain ⟨h,h0,h1⟩ := e
  exact ⟨vary (𝟙 _) h,(vary_end _ _ _).trans (by rw [h0,Category.id_comp]),
    (vary_end _ _ _).trans (by rw [h1,Category.id_comp])⟩

/-- The two comma-nerve homotopies become a single homotopy after
precomposition into a Kan target, in the entire internal mapping space. -/
theorem comma_test (T : SSet.{u}) [SSet.KanComplex T] :
    EquivMap (Spaces.restrict collapse T) := by
  letI := Spaces.internal_kan weight T
  have e := act_on_maps (T := T) comma_contraction.1
  have d := act_on_maps (T := T) comma_contraction.2
  have w := e.trans d.symm
  rw [Spaces.restrict,MonoidalClosed.pre_id,← Spaces.Straight.restrict_comp] at w
  refine ⟨Spaces.restrict point T,?_,w⟩
  rw [Spaces.Straight.restrict_comp,show point ≫ collapse = 𝟙 (𝟙_ SSet.{u}) from rfl,
    Spaces.restrict,MonoidalClosed.pre_id]
  exact ⟨Spaces.Straight.fst _,rfl,rfl⟩

end GLCFoundations.FieldStages.Weights.Telescope.Idem
