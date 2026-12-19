import GLCPathRectWalk
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PathRect
open scoped Classical LinearPost
open CoherentNerve LinearPost
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}

/-- Strictify the two consecutive arrows by storing the prescribed
coherence inside the first one. The apex stays Z. -/
def raisePath (f : X ⟶ Y) (g : Y ⟶ Z) (p : (hom X Z) _⦋1⦌)
    (e : (hom X Z).δ 0 p = homEquiv' _ _ (f ≫ g)) : X ⟶ bundle g where
  app t := ModuleCat.ofHom
    { toFun := fun x => ⟨((f.app t).hom x, fun _ l i => atMap p i ((X.map l).hom x)), by
        constructor
        · intro s r l m i
          exact (natural p i m _).trans (by dsimp only; rw [X.map_comp]; rfl)
        · intro s l
          have h := congrArg (fun a : (hom X Z) _⦋0⦌ =>
            atMap a (SimplexCategory.const s.unop ⦋0⦌ 0).op ((X.map l).hom x)) e
          exact h.trans (congrArg (g.app s).hom (component f l x).symm)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        refine Prod.ext (map_add (f.app t).hom a b) ?_
        funext s l i
        exact map_add ((atMap p i).comp (X.map l).hom) a b
      map_smul' := by
        intro c a
        apply Subtype.ext
        refine Prod.ext (map_smul (f.app t).hom c a) ?_
        funext s l i
        exact map_smul ((atMap p i).comp (X.map l).hom) c a }
  naturality t s l := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    refine Prod.ext (component f l x).symm ?_
    funext r m i
    change _ = atMap p i ((X.map (l ≫ m)).hom x)
    rw [X.map_comp]; rfl

variable (f : X ⟶ Y) (g : Y ⟶ Z) (p : (hom X Z) _⦋1⦌)
    (e : (hom X Z).δ 0 p = homEquiv' _ _ (f ≫ g))

theorem raise_proj : raisePath f g p e ≫ proj g = f := rfl

theorem raise_walk : pre (raisePath f g p e) (walk g) = p := by
  apply LinearPost.ext
  intro s i x
  change atMap p i ((X.map (𝟙 s)).hom x) = _
  rw [X.map_id]; rfl

theorem pre_end (j : X ⟶ bundle g) :
    (hom X Z).δ 0 (pre j (walk g)) = homEquiv' _ _ ((j ≫ proj g) ≫ g) := by
  change LinearPost.compose ((name j).app _ PUnit.unit) ((hom _ _).δ 0 (walk g)) = _
  rw [walk_end]; rfl

theorem raise_pre (j : X ⟶ bundle g) :
    raisePath (j ≫ proj g) g (pre j (walk g)) (pre_end g j) = j := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext s l i
  change part ((j.app s).hom ((X.map l).hom x)) (𝟙 s) i = _
  rw [← component]
  exact congrArg (fun m => part ((j.app t).hom x) m i) (comp_id l)

theorem raise_start (h : X ⟶ Z) (b : (hom X Z).δ 1 p = homEquiv' _ _ h) :
    raisePath f g p e ≫ start g = h := by
  apply (homEquiv' _ _).injective
  change LinearPost.compose ((name (raisePath f g p e)).app _ PUnit.unit)
    (homEquiv' _ _ (start g)) = _
  rw [← walk_start]
  change (hom X Z).δ 1 (pre (raisePath f g p e) (walk g)) = _
  rw [raise_walk,b]

end GLCFoundations.PathRect
