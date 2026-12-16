import GLCSpanTransfer

/-! # Contractible right mapping spaces from the cone square in the full span undercategory -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (fixedOpp k T f 0) _⦋0⦌) {n m : ℕ}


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

/-- Right-mapping-space initiality criterion with the target ranging over
*all* vertices of the full span undercategory. -/
theorem cone_right_contractible :
    letI := mappingSimplicialCategory (A := A) k
    ∀ y : (under (edge f) (edge (0 : F ⟶ (0 : CochainComplex A ℤ)))) _⦋0⦌,
    let M := Right.space (Under.vertex (squarePoint k f)) y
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
  let z : (fixedOpp k Y f 0) _⦋0⦌ :=
    ⟨⟨y.left,y.front,e⟩,⟨y.right,y.other,(same_tail y).symm.trans e⟩,y.shared⟩
  exact ⟨coneCenter k Y f z,coneCylinder k Y f z,coneCylinder_start k Y f z,coneCylinder_end k Y f z⟩

end GLCFoundations.ConeTrack
