import GLCFlagGeometry
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} (D : Finset J ⥤ Kan.{u}) {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

abbrev Index (J : Type u) := SSet.uliftFunctor.{u+1}.obj (CategoryTheory.nerve (Finset J))
abbrev Word (J : Type u) (p : ℕ) := ComposableArrows (Finset J) p
abbrev res (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) := (CategoryTheory.nerve (Finset J)).map f.op d
abbrev atD (d : Word J p) (i : V.{u} p) := D.obj (d.obj i.down)

def diagram : Index J ⟶ nerve.{u} where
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
@[ext] structure Tracks (Y : Kan.{u}) (P : SSet.{u}) where
  run : ∀ {p} (d : Word J p) (i : V.{u} p), Right.leg i ⊗ P ⟶ sHom (atD D d i) Y
  prepend : ∀ {p} (d : Word J p) {i i' : V.{u} p} {t}
      (x : (paths i' i).obj t) (u : (Right.leg i).obj t) (v : P.obj t),
    (run d i').app t (Right.join (before x) u,v) =
      (Bridge.pre (arrow D d x) Y).app t ((run d i).app t (u,v))
  pull : ∀ {p q} (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) {i : V.{u} q} {t}
      (u : (Right.leg i).obj t) (v : P.obj t),
    (run (res d f) i).app t (u,v) = (run d (act f i)).app t (send f u,v)

/-- An enriched cone has these maps at each parameter vertex, with
postcomposition along paths of the variable apex simplex. -/
@[ext] structure Grid (a : nerve.{u} _⦋n⦌) where
  atVertex : ∀ j : V.{u} n, Tracks D (Bridge.atPt a j) (link j)
  suffix : ∀ {p} (d : Word J p) {i : V.{u} p} {j j' : V.{u} n} {t}
      (u : (Right.leg i).obj t) (v : (link j).obj t) (x : (paths j j').obj t),
    ((atVertex j').run d i).app t (u,Right.join v (upPath x)) =
      (sHomComp _ _ _).app t (((atVertex j).run d i).app t (u,v),(a.map _ _).app t x)

end GLCFoundations.Spaces.Subsets
