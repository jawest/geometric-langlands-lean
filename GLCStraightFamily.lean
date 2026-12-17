import GLCSpacesTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}

/-- A point in the space of compatible paths. The i-th leg is the
start of the i-th path. -/
@[ext] structure Family (r : ∀ i, Z (i+1) ⟶ Z i) (t : SimplexCategoryᵒᵖ) where
  p : ∀ i, (EndpointPath.path (Z i)).obj t
  seam : ∀ i, (EndpointPath.eval (Z i) 1).app t (p i) =
    (r i).app t ((EndpointPath.eval (Z (i+1)) 0).app t (p (i+1)))

def space (r : ∀ i, Z (i+1) ⟶ Z i) : SSet.{u} where
  obj := Family r
  map φ x := ⟨fun i => (EndpointPath.path (Z i)).map φ (x.p i),fun i => by
    rw [FunctorToTypes.naturality,FunctorToTypes.naturality,x.seam,FunctorToTypes.naturality]⟩
  map_id _ := by
    funext x
    apply Family.ext
    funext i
    exact FunctorToTypes.map_id_apply (EndpointPath.path (Z i)) (x.p i)
  map_comp a b := by
    funext x
    apply Family.ext
    funext i
    exact FunctorToTypes.map_comp_apply (EndpointPath.path (Z i)) a b (x.p i)

def coord (r : ∀ i, Z (i+1) ⟶ Z i) (i : ℕ) : space r ⟶ EndpointPath.path (Z i) where
  app _ x := x.p i
  naturality _ _ _ := rfl

def watch (a : P ⟶ space r) (i : ℕ) := run (a ≫ coord r i)
abbrev leg (a : P ⟶ space r) (i : ℕ) := endpoint P 0 ≫ watch a i

theorem seam (a : P ⟶ space r) (i : ℕ) :
    endpoint P 1 ≫ watch a i = leg a (i+1) ≫ r i := by
  rw [leg,watch,watch,run_eval,run_eval]
  exact NatTrans.ext (funext fun t => funext fun x => (a.app t x).seam i)

theorem watch_pre (f : Q ⟶ P) (a : P ⟶ space r) (i : ℕ) :
    watch (f ≫ a) i = f ▷ I ≫ watch a i := by
  rw [watch,assoc,run_pre,watch]

theorem family_ext {a b : P ⟶ space r} (h : ∀ i, watch a i = watch b i) : a = b := by
  apply NatTrans.ext
  funext t x
  apply Family.ext
  funext i
  exact congrFun (NatTrans.congr_app (run_injective (h i)) t) x

def pack (r : ∀ i, Z (i+1) ⟶ Z i) (p : ∀ i, P ⊗ I ⟶ Z i)
    (e : ∀ i, endpoint P 1 ≫ p i = (endpoint P 0 ≫ p (i+1)) ≫ r i) :
    P ⟶ space r where
  app t x := ⟨fun i => (transpose (p i)).app t x,fun i => by
    have h := e i
    rw [← run_transpose (p i),← run_transpose (p (i+1)),run_eval,run_eval] at h
    exact congrFun (NatTrans.congr_app h t) x⟩
  naturality _ _ φ := by
    funext x
    apply Family.ext
    funext i
    exact congrFun ((transpose (p i)).naturality φ) x

theorem watch_pack (r : ∀ i, Z (i+1) ⟶ Z i) (p : ∀ i, P ⊗ I ⟶ Z i)
    (e : ∀ i, endpoint P 1 ≫ p i = (endpoint P 0 ≫ p (i+1)) ≫ r i) (i : ℕ) :
    watch (pack r p e) i = p i := run_transpose (p i)

end GLCFoundations.Spaces.Straight
