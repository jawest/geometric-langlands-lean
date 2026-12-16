import GLCCospanLeft
import GLCSignedCospanTransfer

/-! # Contract the reflected mapping spaces by the flag deformation -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedCospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open FiberCone FiberCone.Cospan FiberCone.Cospan.Terminal
open ConeTrack (sumFilm lower upper glue glue_triangles)
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ}
variable (f : G ⟶ F) (g : Z ⟶ F) [HasBinaryBiproduct G Z]
  [HasHomotopyCofiber (signed f g)]
local notation "D" => signed f g
local notation "P" => FiberCone.obj (signed f g)
variable (d : Tip k T f g) {n m : ℕ}
set_option maxRecDepth 4096

theorem tip_pull (p : Box.{u} m ⟶ Box.{u} n) :
    (baseRecord k T f g d n).encode.pull p = (baseRecord k T f g d m).encode := by
  rw [← Recording.encode_pull]
  rfl

def centerSweep (n : ℕ) : Sweep k T f g d n where
  input := baseRecord k T f g d n
  time := SimplexCategory.const _ _ 0
  coherent := by
    intro t a a' i _ _ _
    change (baseRecord k T f g d n).encode.main.app t ((select (SimplexCategory.const _ _ 0)).app t a) =
      (baseRecord k T f g d n).encode.main.app t ((select (SimplexCategory.const _ _ 0)).app t a')
    rw [select_start,select_start]
  clean := Channels.sweep_clean _ _ (.inr rfl)
  tip := by rw [Channels.sweep_empty,tip_pull]

def coneCenter : 𝟙_ SSet.{max u v} ⟶ reflectedMaps k T f g d where
  app t _ := (centerSweep k T f g d t.unop.len).build
  naturality s t θ := by
    funext _
    apply Sweep.reindex (centerSweep k T f g d s.unop.len) (centerSweep k T f g d t.unop.len)
      (arr θ.unop)
    exact (congrArg (fun y : Channels k T D (Box t.unop.len) =>
      y.sweep (SimplexCategory.const _ _ 0)) (tip_pull k T f g d (image (arr θ.unop))).symm).trans
        (Channels.sweep_image _ (SimplexCategory.const _ _ 0) (arr θ.unop))

variable (x : (reflectedMaps k T f g d) _⦋n⦌) (b : Time n)

theorem capture_clean : (capture k T f g d x).encode.Clean := by
  constructor
  · intro t a i h p
    exact congrFun (NatTrans.congr_app
      (congrArg Channels.w (capture_post k T f g d x i)) t) (⟨a,h⟩,p)
  intro t a i h p
  exact congrFun (NatTrans.congr_app
    (congrArg Channels.v (capture_post k T f g d x i)) t) (⟨a,h⟩,p)

def moveCone : Sweep k T f g d n where
  input := capture k T f g d x
  time := b
  coherent := Coherent.select_pre (capture_coherent k T f g d x) b
  clean := Channels.sweep_clean _ _ (.inl (capture_clean k T f g d x))
  tip := by rw [Channels.sweep_empty,← Recording.encode_pull,capture_empty]

theorem moveCone_start :
    (moveCone k T f g d x (SimplexCategory.const _ _ 0)).build = (centerSweep k T f g d n).build := by
  apply Sweep.same
  change (capture k T f g d x).encode.sweep (SimplexCategory.const _ _ 0) = _
  rw [Channels.sweep_start,← Recording.encode_pull,capture_empty]
  rfl

theorem moveCone_end :
    (moveCone k T f g d x (SimplexCategory.const _ _ 1)).build = x :=
  Sweep.recover _ x (Channels.sweep_end (capture k T f g d x).encode)

theorem moveCone_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (moveCone k T f g d ((reflectedMaps k T f g d).map θ.op x) (θ ≫ b)).build =
      (reflectedMaps k T f g d).map θ.op (moveCone k T f g d x b).build := by
  apply Sweep.reindex
  change (capture k T f g d _).encode.sweep (θ ≫ b) = _
  rw [capture_pull,Recording.encode_pull,Channels.sweep_image]
  rfl

def coneCylinder : reflectedMaps k T f g d ⊗ I ⟶ reflectedMaps k T f g d where
  app t a := (moveCone (n := t.unop.len) k T f g d a.1 a.2.down).build
  naturality s t θ := by
    funext a
    exact moveCone_pull (n := s.unop.len) (m := t.unop.len) k T f g d a.1 a.2.down (arr θ.unop)

theorem coneCylinder_start :
    endpoint _ 0 ≫ coneCylinder k T f g d = ChosenFiniteProducts.toUnit _ ≫ coneCenter k T f g d := by
  apply NatTrans.ext
  funext t a
  exact moveCone_start (n := t.unop.len) k T f g d a

theorem coneCylinder_end : endpoint _ 1 ≫ coneCylinder k T f g d = 𝟙 _ := by
  apply NatTrans.ext
  funext t a
  exact moveCone_end (n := t.unop.len) k T f g d a

theorem reflected_contractible : Reflection.contracts (reflectedMaps k T f g d) :=
  ⟨coneCenter k T f g d,coneCylinder k T f g d,
    coneCylinder_start k T f g d,coneCylinder_end k T f g d⟩

end GLCFoundations.SignedCospan
