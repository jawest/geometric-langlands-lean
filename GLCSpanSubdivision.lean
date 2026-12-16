import GLCSpanFactor

/-!
# The barycentric Ex construction and evaluation of right simplices

The test for dimension n is the nerve of the poset of nonempty
subsets of [n]. Reindex by direct image, including degeneracies.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


abbrev Grid (n : ℕ) : SSet.{max u v} where
  obj t := ULift.{v} {a : (Box.{u} n).obj t // ∀ r, (a r).Nonempty}
  map θ a := ULift.up ⟨(Box n).map θ a.down.val,fun _ => a.down.property _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def gridMap (θ : ⦋m⦌ ⟶ ⦋n⦌) : Grid.{u,v} m ⟶ Grid.{u,v} n where
  app t a := ULift.up ⟨(image θ).app t a.down.val,fun r => (a.down.property r).image _⟩
  naturality _ _ _ := rfl

theorem grid_id : gridMap.{u,v} (𝟙 ⦋n⦌) = 𝟙 _ := by
  apply NatTrans.ext
  funext t a
  apply ULift.ext
  apply Subtype.ext
  apply OrderHom.ext
  exact funext (fun r => Set.image_id (a.down.val r))

theorem grid_comp (θ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋m⦌ ⟶ ⦋n⦌) :
    gridMap.{u,v} (θ ≫ ψ) = gridMap θ ≫ gridMap ψ := by
  apply NatTrans.ext
  funext t a
  apply ULift.ext
  apply Subtype.ext
  apply OrderHom.ext
  funext r
  exact (Set.image_image (act ψ) (act θ) (a.down.val r)).symm

def Ex (K : SSet.{max u v}) : SSet.{max u v} where
  obj t := Grid.{u,v} t.unop.len ⟶ K
  map θ p := gridMap (arr θ.unop) ≫ p
  map_id t := by
    funext p
    change gridMap (𝟙 ⦋t.unop.len⦌) ≫ p = p
    rw [grid_id,Category.id_comp]
  map_comp θ ψ := by
    funext p
    exact (congrArg (fun a => a ≫ p) (grid_comp (arr ψ.unop) (arr θ.unop))).trans (Category.assoc _ _ _)

def exMap {K L : SSet.{max u v}} (f : K ⟶ L) : Ex.{u,v} K ⟶ Ex.{u,v} L where
  app _ a := a ≫ f
  naturality _ _ _ := rfl

def anchor (a : (Grid.{u,v} n).obj t) : V.{u} n := (a.down.property 0).choose

theorem through (a : (Grid.{u,v} n).obj t) : Through a.down.val (anchor a) :=
  fun r => a.down.val.monotone (Fin.zero_le r) (a.down.property 0).choose_spec

variable {K : SSet.{u}}

def sample (z : Family K n) : Grid.{u,v} n ⟶ SSet.uliftFunctor.{v}.obj K where
  app t a := ULift.up ((z.maps (anchor a)).app t (suffix (through a)))
  naturality t s θ := by
    funext a
    apply ULift.ext
    have h : Through (((Grid n).map θ a).down.val) (anchor a) := fun _ => through a _
    refine (suffix_agree z (through ((Grid n).map θ a)) h).trans ?_
    refine Eq.trans ?_ (congrFun ((z.maps (anchor a)).naturality θ) (suffix (through a)))
    apply congrArg ((z.maps (anchor a)).app s)
    exact flags_ext (fun _ => rfl)

theorem sample_reindex (z : Family K n) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    sample.{u,v} (Family.reindex θ z) = gridMap θ ≫ sample z := by
  apply NatTrans.ext
  funext t a
  apply ULift.ext
  change (z.maps (act θ (anchor a))).app t ((induced θ).app t (suffix (through a))) = _
  rw [suffix_image]
  exact suffix_agree z _ (through ((gridMap θ).app t a))

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

def evaluate (P T : C) : Right.hom P T ⟶ Ex.{u,v} (Right.hom P T) where
  app t z := sample (Right.read (n := t.unop.len) z) ≫ toRight P T
  naturality t s θ := by
    funext z
    change sample (Right.read ((Right.hom P T).map (arr θ.unop).op z)) ≫ toRight P T =
      gridMap (arr θ.unop) ≫ sample (Right.read (n := t.unop.len) z) ≫ toRight P T
    rw [read_naturality,sample_reindex,Category.assoc]

theorem evaluate_read (z : (Right.hom P T) _⦋n⦌) (a : (Grid.{u,v} n).obj t) :
    Right.read (n := t.unop.len) (((evaluate P T).app (op ⦋n⦌) z).app t a) =
      (embed (sHom P T)).app t ((sample (Right.read z)).app t a).down :=
  read_write _

def gate (a : (Box.{u} n).obj t) (b : t.unop ⟶ ⦋1⦌) : (Box.{u} n).obj t where
  toFun r := {y | b.toOrderHom r = 1 ∧ y ∈ a r}
  monotone' := by
    intro r s h y e
    exact ⟨le_antisymm (Fin.le_last _) (e.1.ge.trans (b.toOrderHom.monotone h)),a.monotone h e.2⟩

theorem gate_start (a : (Box.{u} n).obj t) :
    gate a (SimplexCategory.const _ _ 0) = empty n t := by
  apply OrderHom.ext
  funext r
  ext y
  exact iff_of_false (fun e => (show (0 : Fin 2) ≠ 1 by decide) e.1) (fun e => e.elim)

theorem gate_end (a : (Box.{u} n).obj t) :
    gate a (SimplexCategory.const _ _ 1) = a := by
  apply OrderHom.ext
  funext r
  ext y
  exact ⟨fun e => e.2,fun h => ⟨rfl,h⟩⟩

theorem gate_image (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : (Box.{u} m).obj t) (b : t.unop ⟶ ⦋1⦌) :
    (image θ).app t (gate a b) = gate ((image θ).app t a) b := by
  apply OrderHom.ext
  funext r
  ext y
  exact ⟨by rintro ⟨z,⟨e,h⟩,rfl⟩; exact ⟨e,z,h,rfl⟩,
    by rintro ⟨e,z,h,rfl⟩; exact ⟨z,⟨e,h⟩,rfl⟩⟩

end GLCFoundations.CoherentNerve.Span.Under
