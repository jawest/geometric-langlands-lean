import GLCSquareCriterion
import GLCSignedSpanTransfer

/-! # The universal property of the signed cone for an arbitrary span -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex Preadditive
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedSpan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath ConeTrack
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ}
variable (f : F ⟶ G) (g : F ⟶ Z) [HasBinaryBiproduct G Z]
  [HasHomotopyCofiber (signed f g)]
local notation "D" => signed f g
local notation "P" => mappingCone (signed f g)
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

def coneCenter : 𝟙_ SSet.{max u v} ⟶ outgoing k T f g d where
  app t _ := (centerSweep k T f g d t.unop.len).build
  naturality s t θ := by
    funext _
    apply Sweep.reindex (centerSweep k T f g d s.unop.len) (centerSweep k T f g d t.unop.len)
      (arr θ.unop)
    exact (congrArg (fun y : Channels k T D (Box t.unop.len) =>
      y.sweep (SimplexCategory.const _ _ 0)) (tip_pull k T f g d (image (arr θ.unop))).symm).trans
        (Channels.sweep_image _ (SimplexCategory.const _ _ 0) (arr θ.unop))

variable (x : (outgoing k T f g d) _⦋n⦌) (b : Time n)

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
    (moveCone k T f g d ((outgoing k T f g d).map θ.op x) (θ ≫ b)).build =
      (outgoing k T f g d).map θ.op (moveCone k T f g d x b).build := by
  apply Sweep.reindex
  change (capture k T f g d _).encode.sweep (θ ≫ b) = _
  rw [capture_pull,Recording.encode_pull,Channels.sweep_image]
  rfl

def coneCylinder : outgoing k T f g d ⊗ I ⟶ outgoing k T f g d where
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

/-- Right-mapping-space initiality criterion with the target ranging over
*all* vertices of the full span undercategory. -/
theorem cone_right_contractible :
    letI := mappingSimplicialCategory (A := A) k
    ∀ y : (under (edge f) (edge g)) _⦋0⦌,
    let M := Right.space (Under.vertex (center k f g)) y
    ∃ (p : 𝟙_ SSet.{max u v} ⟶ M) (H : M ⊗ I ⟶ M),
      endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p ∧ endpoint _ 1 ≫ H = 𝟙 _ := by
  letI := mappingSimplicialCategory (A := A) k
  intro y
  obtain ⟨Y,hY⟩ := (simplicialNerveVertices (C := CochainComplex A ℤ)).symm.surjective
    ((Under.target _ _).app _ y)
  have e : (SimplicialNerve (CochainComplex A ℤ)).map (tailBlock 0).op y.left =
      (SimplicialNerve _).map (collapse 0).op (Right.point Y) := by
    rw [show collapse 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
      op_id,FunctorToTypes.map_id_apply]
    exact hY.symm
  let z : Tip k Y f g :=
    ⟨⟨y.left,y.front,e⟩,⟨y.right,y.other,(same_tail y).symm.trans e⟩,y.shared⟩
  exact ⟨coneCenter k Y f g z,coneCylinder k Y f g z,coneCylinder_start k Y f g z,coneCylinder_end k Y f g z⟩


/-- Initiality in the full quasicategory of cocones. -/
theorem initial :
    letI := mappingSimplicialCategory (A := A) k
    RightInitial (Under.vertex (center k f g)) := by
  letI := mappingSimplicialCategory (A := A) k
  letI : SSet.Quasicategory (SimplicialNerve (CochainComplex A ℤ)) :=
    mappingNerve_quasicategory k
  exact ⟨Under.quasicategory (edge f) (edge g),cone_right_contractible k f g⟩

/-- The two actual triangles exhibit the signed cone as a pushout. -/
theorem pushout : Square.IsPushout (reference k f g) := by
  letI := mappingSimplicialCategory (A := A) k
  exact (Square.at_under (Q := reference k f g) (Under.vertex (center k f g))
    (reference_faces k f g).1.symm (reference_faces k f g).2.symm).mpr (initial k f g)

theorem starts :
    letI := mappingSimplicialCategory (A := A) k
    Square.Starts (reference k f g) (edge f) (edge g) := by
  letI := mappingSimplicialCategory (A := A) k
  unfold Square.Starts Square.lo Square.hi
  rw [(reference_faces k f g).1,(reference_faces k f g).2]
  exact ⟨(triL_faces k f g).1,(triR_faces k f g).1⟩

theorem comparison (Q : Square.Diagram (mappingNerve (A := A) k))
    (h : letI := mappingSimplicialCategory (A := A) k
         Square.Starts Q (edge f) (edge g)) :
    ∃ a b, Square.Post (reference k f g) Q a b ∧
      (Square.IsPushout Q ↔ IsIso (Cylinder.classOf (mappingNerve k) (Square.tip a))) := by
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨a,b,e⟩ := Square.post_exists (starts k f g) h (pushout k f g)
  exact ⟨a,b,e,Square.pushout_test k e (pushout k f g)⟩

end GLCFoundations.SignedSpan
