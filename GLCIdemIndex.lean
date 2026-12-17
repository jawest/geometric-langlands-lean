import GLCBridgeTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k}

/-- The ordinary indexing category for a coherent idempotent. Its nerve has
one nondegenerate string of nonidentity arrows in every positive degree. -/
inductive Shape where
  | star

instance shapeCategory : SmallCategory Shape where
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

def e : Shape.star ⟶ Shape.star := false

theorem distinct : e ≠ 𝟙 Shape.star :=
  show false ≠ true from by decide

theorem square : e ≫ e = e := rfl

/-- Identities stay identities, every strict increase goes to e. -/
def index : ℕ ⥤ Shape where
  obj _ := .star
  map {i j} _ := if i = j then 𝟙 Shape.star else e
  map_id _ := if_pos rfl
  map_comp := by
    intro i j l a b
    have := leOfHom a
    have := leOfHom b
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,Category.id_comp]
    by_cases g : j = l
    · subst l
      rw [if_pos rfl,Category.comp_id]
    rw [if_neg (show i ≠ l by omega),if_neg h,if_neg g,square]

theorem index_strict {i j : ℕ} (h : i < j) : index.map (homOfLE h.le) = e :=
  if_neg h.ne

abbrev shape := SSet.uliftFunctor.{u}.obj (nerve Shape)
abbrev along : naturals.{u} ⟶ shape.{u} := SSet.uliftFunctor.{u}.map (nerveMap index)

abbrev repeatMap (p : X ⟶ X) : ∀ _ : ℕ, X ⟶ X := fun _ => p

def action (p : X ⟶ X) (h : p ≫ p = p) : Shape ⥤ Ch k where
  obj _ := X
  map a := if (show Bool from a) then 𝟙 X else p
  map_id _ := rfl
  map_comp := by
    intro i j l a b
    change (if (show Bool from a) && (show Bool from b) then 𝟙 X else p) =
      (if (show Bool from a) then 𝟙 X else p) ≫ (if (show Bool from b) then 𝟙 X else p)
    cases (show Bool from a) <;> cases (show Bool from b) <;> simp [h]

theorem action_e (p : X ⟶ X) (h : p ≫ p = p) : (action p h).map e = p := rfl

/-- All higher coherences are the actual strict simplices of the
field-complex coherent nerve. -/
def diagram (p : X ⟶ X) (h : p ≫ p = p) : shape ⟶ ambient k where
  app _ a := strict (a.down ⋙ action p h)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

end GLCFoundations.FieldStages.Weights.Telescope.Idem
