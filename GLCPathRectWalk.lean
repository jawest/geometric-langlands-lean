import GLCPathRectBundle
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

def walk (g : Y ⟶ Z) : (hom (bundle g) Z) _⦋1⦌ :=
  ⟨fun s i => { toFun := fun a => part a (𝟙 s) i
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }, by
    intro s r i f a
    have h := a.property.1 (𝟙 s) f i
    rw [id_comp] at h
    exact h.trans (congrArg (fun l => part a l (i ≫ f)) (comp_id f).symm)⟩

def start (g : Y ⟶ Z) : bundle g ⟶ Z :=
  (homEquiv' _ _).symm ((hom (bundle g) Z).δ 1 (walk g))

theorem walk_start (g : Y ⟶ Z) :
    (hom (bundle g) Z).δ 1 (walk g) = homEquiv' _ _ (start g) :=
  ((homEquiv' (bundle g) Z).apply_symm_apply ((hom (bundle g) Z).δ 1 (walk g))).symm

theorem walk_end (g : Y ⟶ Z) :
    (hom (bundle g) Z).δ 0 (walk g) = homEquiv' _ _ (proj g ≫ g) := by
  apply LinearPost.ext
  intro s i a
  have h := a.property.2 (𝟙 s)
  rw [Y.map_id] at h
  have q : (SimplexCategory.δ (0 : Fin 2)).op ≫ i = stop s 1 := by
    apply Quiver.Hom.unop_inj
    ext l : 3
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (i.unop.toOrderHom l) = (1 : Fin 2)
    rw [@Subsingleton.elim (Fin 1) _ (i.unop.toOrderHom l) 0]; rfl
  change part a (𝟙 s) ((SimplexCategory.δ (0 : Fin 2)).op ≫ i) = _
  rw [q]; exact h

def back (g : Y ⟶ Z) : Y ⟶ bundle g where
  app t := ModuleCat.ofHom
    { toFun := fun y => ⟨(y, fun s f _ => (g.app s).hom ((Y.map f).hom y)), by
        constructor
        · intro s r f l i
          exact (component g l _).trans (by dsimp only; rw [Y.map_comp]; rfl)
        · intro s f; rfl⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext s f i
        exact map_add ((g.app s).hom.comp (Y.map f).hom) a b
      map_smul' := by
        intro c a
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext s f i
        exact map_smul ((g.app s).hom.comp (Y.map f).hom) c a }
  naturality t s l := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext r f i
    change _ = (g.app r).hom ((Y.map (l ≫ f)).hom a)
    rw [Y.map_comp]; rfl

theorem back_proj (g : Y ⟶ Z) : back g ≫ proj g = 𝟙 Y := rfl

def pre (f : X ⟶ Y) (p : (hom Y Z) _⦋1⦌) : (hom X Z) _⦋1⦌ :=
  LinearPost.compose ((name f).app _ PUnit.unit) p

theorem back_walk (g : Y ⟶ Z) : pre (back g) (walk g) = (name g).app _ PUnit.unit := by
  apply LinearPost.ext
  intro s i y
  change (g.app s).hom ((Y.map (𝟙 s)).hom y) = _
  rw [Y.map_id]; rfl

end GLCFoundations.PathRect
