import GLCCospanTransfer

/-! # Contractible right mapping spaces in the reflected cone category -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan.Terminal
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule PathExtension EndpointPath
open ConeTrack (rightMaps rightIso sumFilm swapTimes)
open ConeTrack.Lift
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (dualFiber k T f 0) _⦋0⦌) {n m : ℕ}

theorem tip_pull (p : Box.{u} m ⟶ Box.{u} n) :
    (tipRecord k T f d n).encode.pull p = (tipRecord k T f d m).encode := by
  rw [← Recording.encode_pull]
  rfl

def centerMotion (n : ℕ) : Motion k T f d n where
  input := tipRecord k T f d n
  time := SimplexCategory.const _ _ 0
  coherent := by
    intro t a a' i _ _ _
    change (tipRecord k T f d n).encode.main.app t ((select (SimplexCategory.const _ _ 0)).app t a) =
      (tipRecord k T f d n).encode.main.app t ((select (SimplexCategory.const _ _ 0)).app t a')
    rw [select_start,select_start]
  clean := Channels.sweep_clean _ _ (.inr rfl)
  tip := by rw [Channels.sweep_empty,tip_pull]

def coneCenter : 𝟙_ SSet.{max u v} ⟶ coneMorphisms k T f d where
  app t _ := (centerMotion k T f d t.unop.len).build
  naturality s t θ := by
    funext _
    apply Motion.reindex (centerMotion k T f d s.unop.len) (centerMotion k T f d t.unop.len)
      (arr θ.unop)
    exact (congrArg (fun y : Channels k T f (Box t.unop.len) =>
      y.sweep (SimplexCategory.const _ _ 0)) (tip_pull k T f d (image (arr θ.unop))).symm).trans
        (Channels.sweep_image _ (SimplexCategory.const _ _ 0) (arr θ.unop))

variable (x : (coneMorphisms k T f d) _⦋n⦌) (b : Time n)

theorem record_clean : (record k T f d x).encode.Clean := by
  constructor
  · intro t a i h p
    exact congrFun (NatTrans.congr_app
      (congrArg Channels.w (record_post k T f d x i)) t) (⟨a,h⟩,p)
  intro t a i h p
  exact congrFun (NatTrans.congr_app
    (congrArg Channels.v (record_post k T f d x i)) t) (⟨a,h⟩,p)

def moveCone : Motion k T f d n where
  input := record k T f d x
  time := b
  coherent := Coherent.select_pre (record_coherent k T f d x) b
  clean := Channels.sweep_clean _ _ (.inl (record_clean k T f d x))
  tip := by rw [Channels.sweep_empty,← Recording.encode_pull,record_empty]

theorem moveCone_start :
    (moveCone k T f d x (SimplexCategory.const _ _ 0)).build = (centerMotion k T f d n).build := by
  apply Motion.same
  change (record k T f d x).encode.sweep (SimplexCategory.const _ _ 0) = _
  rw [Channels.sweep_start,← Recording.encode_pull,record_empty]
  rfl

theorem moveCone_end :
    (moveCone k T f d x (SimplexCategory.const _ _ 1)).build = x :=
  Motion.recover _ x (Channels.sweep_end (record k T f d x).encode)

theorem moveCone_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (moveCone k T f d ((coneMorphisms k T f d).map θ.op x) (θ ≫ b)).build =
      (coneMorphisms k T f d).map θ.op (moveCone k T f d x b).build := by
  apply Motion.reindex
  change (record k T f d _).encode.sweep (θ ≫ b) = _
  rw [record_pull,Recording.encode_pull,Channels.sweep_image]
  rfl

def coneCylinder : coneMorphisms k T f d ⊗ I ⟶ coneMorphisms k T f d where
  app t a := (moveCone (n := t.unop.len) k T f d a.1 a.2.down).build
  naturality s t θ := by
    funext a
    exact moveCone_pull (n := s.unop.len) (m := t.unop.len) k T f d a.1 a.2.down (arr θ.unop)

theorem coneCylinder_start :
    endpoint _ 0 ≫ coneCylinder k T f d = ChosenFiniteProducts.toUnit _ ≫ coneCenter k T f d := by
  apply NatTrans.ext
  funext t a
  exact moveCone_start (n := t.unop.len) k T f d a

theorem coneCylinder_end : endpoint _ 1 ≫ coneCylinder k T f d = 𝟙 _ := by
  apply NatTrans.ext
  funext t a
  exact moveCone_end (n := t.unop.len) k T f d a

end GLCFoundations.FiberCone.Cospan.Terminal
