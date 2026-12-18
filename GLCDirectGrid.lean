import GLCUnionFlagTest

/-! Mixed simplices for a strict diagram indexed by finite subsets.
The flag decomposition is implemented for arbitrary simplicial categories
in this universe, so that the target can be the field-complex nerve itself. -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
abbrev res {J : Type u} (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) := Spaces.Subsets.res d f
abbrev node (a : (SimplicialNerve C) _⦋n⦌) (i : V.{u} n) := a.obj (pt i)
abbrev prep {X Y : C} (f : X ⟶ Y) (Z : C) : sHom Y Z ⟶ sHom X Z :=
  (λ_ (sHom Y Z)).inv ≫ (eHomEquiv SSet f ▷ sHom Y Z) ≫ sHomComp X Y Z
theorem precomp (Z : C) {X Y : C} (f : X ⟶ Y) :
    (λ_ (sHom Y Z)).inv ≫ (eHomEquiv SSet f ▷ sHom Y Z) ≫ sHomComp X Y Z = prep f Z := rfl

variable {J : Type u} (D : Finset J ⥤ C) {X Y Z : C}
variable {a : (SimplicialNerve C) _⦋n⦌} {b : (SimplicialNerve C) _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

abbrev Index (J : Type u) := SSet.uliftFunctor.{u+1}.obj (CategoryTheory.nerve (Finset J))
abbrev atD (d : Word J p) (i : V.{u} p) := D.obj (d.obj i.down)

def diagram : Index J ⟶ (SimplicialNerve C) where
  app _ z := strict (z.down ⋙ D)
  naturality := by
    intro s t θ
    funext z
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

abbrev Data := ConeData (diagram D)
abbrev arrow (d : Word J p) (x : (paths i' i).obj t) : atD D d i' ⟶ atD D d i :=
  D.map (d.map (homOfLE (show i'.down ≤ i.down from SimplicialThickening.Path.le
    (J := V p) (i := i') (j := i) (x.obj 0))))

/-- Parameterized compatible maps on all strings of stages. Prefix
composition acts by restriction. Reindexing includes repeated vertices. -/
@[ext] structure Tracks (Y : C) (P : SSet.{u}) where
  run : ∀ {p} (d : Word J p) (i : V.{u} p), Right.leg i ⊗ P ⟶ sHom (atD D d i) Y
  prepend : ∀ {p} (d : Word J p) {i i' : V.{u} p} {t}
      (x : (paths i' i).obj t) (u : (Right.leg i).obj t) (v : P.obj t),
    (run d i').app t (Right.join (before x) u,v) =
      (prep (arrow D d x) Y).app t ((run d i).app t (u,v))
  pull : ∀ {p q} (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) {i : V.{u} q} {t}
      (u : (Right.leg i).obj t) (v : P.obj t),
    (run (res d f) i).app t (u,v) = (run d (act f i)).app t (send f u,v)

/-- An enriched cone has these maps at each parameter vertex, with
postcomposition along paths of the variable apex simplex. -/
@[ext] structure Grid (a : (SimplicialNerve C) _⦋n⦌) where
  atVertex : ∀ j : V.{u} n, Tracks D (node a j) (link j)
  suffix : ∀ {p} (d : Word J p) {i : V.{u} p} {j j' : V.{u} n} {t}
      (u : (Right.leg i).obj t) (v : (link j).obj t) (x : (paths j j').obj t),
    ((atVertex j').run d i).app t (u,Right.join v (upPath x)) =
      (sHomComp _ _ _).app t (((atVertex j).run d i).app t (u,v),(a.map _ _).app t x)
end GLCFoundations.FieldStages.Weights.Direct
