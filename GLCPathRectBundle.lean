import GLCLinearPostTest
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

abbrev Time (s : SimplexCategoryᵒᵖ) := op ⦋1⦌ ⟶ s

def stop (s : SimplexCategoryᵒᵖ) (j : Fin 2) : Time s :=
  (SimplexCategory.const s.unop ⦋1⦌ j).op

/-- The pullback of the final evaluation on paths along g.
Coordinates include all restrictions of the simplex. -/
def data (g : Y ⟶ Z) (t : SimplexCategoryᵒᵖ) :
    Submodule k (Y.obj t × (∀ s : SimplexCategoryᵒᵖ, (t ⟶ s) → Time s → Z.obj s)) where
  carrier a := (∀ {s r} (f : t ⟶ s) (l : s ⟶ r) (i : Time s),
    (Z.map l).hom (a.2 s f i) = a.2 r (f ≫ l) (i ≫ l)) ∧
    ∀ {s} (f : t ⟶ s), a.2 s f (stop s 1) = (g.app s).hom ((Y.map f).hom a.1)
  zero_mem' := ⟨fun _ l _ => map_zero (Z.map l).hom, fun f =>
    (map_zero ((g.app _).hom.comp (Y.map f).hom)).symm⟩
  add_mem' := by
    intro a b ha hb
    constructor
    · intro s r f l i
      exact (map_add (Z.map l).hom (a.2 s f i) (b.2 s f i)).trans
        (congrArg₂ (· + ·) (ha.1 f l i) (hb.1 f l i))
    · intro s f
      exact (congrArg₂ (· + ·) (ha.2 f) (hb.2 f)).trans
        (map_add ((g.app s).hom.comp (Y.map f).hom) a.1 b.1).symm
  smul_mem' := by
    intro c a ha
    constructor
    · intro s r f l i
      exact (map_smul (Z.map l).hom c (a.2 s f i)).trans (congrArg (c • ·) (ha.1 f l i))
    · intro s f
      exact (congrArg (c • ·) (ha.2 f)).trans
        (map_smul ((g.app s).hom.comp (Y.map f).hom) c a.1).symm

def restrict (g : Y ⟶ Z) (f : t ⟶ s) : data g t →ₗ[k] data g s where
  toFun a := ⟨((Y.map f).hom a.val.1, fun _ l => a.val.2 _ (f ≫ l)), by
    constructor
    · intro r u l m i
      exact (a.property.1 (f ≫ l) m i).trans (by rw [assoc])
    · intro r l
      exact (a.property.2 (f ≫ l)).trans (by rw [Y.map_comp]; rfl)⟩
  map_add' a b := Subtype.ext (Prod.ext (map_add (Y.map f).hom a.val.1 b.val.1) rfl)
  map_smul' c a := Subtype.ext (Prod.ext (map_smul (Y.map f).hom c a.val.1) rfl)

def bundle (g : Y ⟶ Z) : Obj k where
  obj t := ModuleCat.of k (data g t)
  map f := ModuleCat.ofHom (restrict g f)
  map_id t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Prod.ext
    · change (Y.map (𝟙 t)).hom a.val.1 = a.val.1
      rw [Y.map_id]; rfl
    · funext s l
      exact congrArg (a.val.2 s) (id_comp l)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Prod.ext
    · change (Y.map (f ≫ g)).hom a.val.1 = _
      rw [Y.map_comp]; rfl
    · funext s l
      exact congrArg (a.val.2 s) (assoc f g l)

variable {g : Y ⟶ Z}

abbrev base (a : (bundle g).obj t) := a.val.1
abbrev part (a : (bundle g).obj t) (f : t ⟶ s) (i : Time s) := a.val.2 _ f i

def proj (g : Y ⟶ Z) : bundle g ⟶ Y where
  app _ := ModuleCat.ofHom { toFun := base, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

theorem component (f : X ⟶ Y) (l : t ⟶ s) (x : X.obj t) :
    (Y.map l).hom ((f.app t).hom x) = (f.app s).hom ((X.map l).hom x) :=
  congrArg (fun v => ModuleCat.Hom.hom v x) (f.naturality l).symm

end GLCFoundations.PathRect
