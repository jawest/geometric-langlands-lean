import GLCCospanDeformation
import GLCCospanSource

/-! # A homotopy equivalence over the right mapping space into F

In the reflected coordinates, move the endpoint fiber by its signed
prism homotopy and restore the extra path by subtracting its contraction.
Then transfer both maps and the cylinder to the original cospan.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule PathExtension EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : F ⟶ G)
  {n m : ℕ} {i j : V.{u} n}

open ConeTrack (Extra noExtra rightMaps)
variable (z : (dualFiber k T f Z) _⦋n⦌) (θ : ⦋n⦌ ⟶ ⦋1⦌)

private theorem extra_ext {x y : Extra k G T n} (h : ∀ i, x.val i = y.val i) : x = y := by
  obtain ⟨a,_,_⟩ := x
  obtain ⟨b,_,_⟩ := y
  have e : a = b := funext h
  subst b
  rfl

def restore : Extra k G T n where
  val i := diff (mappingModule k T G)
    ((advance k T f z (SimplexCategory.const _ _ 0)).val i) ((advance k T f z θ).val i)
  compat i j t p a b :=
    congrArg₂ (fun r s : (mappingModule k T G).obj t => r-s)
      ((advance k T f z (SimplexCategory.const _ _ 0)).compat i j t p a b)
      ((advance k T f z θ).compat i j t p a b)
  finish i := by rw [pre_diff, Extra.finish,Extra.finish,diff_self]

theorem restore_pull (ψ : ⦋m⦌ ⟶ ⦋n⦌) (y : V.{u} m) :
    (restore k T f ((dualFiber k T f Z).map ψ.op z) (ψ ≫ θ)).val y =
      (induced ψ ▷ I) ≫ (restore k T f z θ).val (act ψ y) := by
  have e : ψ ≫ SimplexCategory.const _ ⦋1⦌ 0 = SimplexCategory.const _ ⦋1⦌ 0 := rfl
  dsimp only [restore]
  rw [← e,advance_pull,advance_pull,pre_diff]

theorem restore_start :
    restore k T f z (SimplexCategory.const _ _ 0) = noExtra k G T n := by
  apply extra_ext
  intro i
  exact diff_self _ ((advance k T f z (SimplexCategory.const _ _ 0)).val i)

theorem restore_end :
    restore k T f z (SimplexCategory.const _ _ 1) =
      advance k T f z (SimplexCategory.const _ _ 0) := by
  apply extra_ext
  intro i
  dsimp only [restore]
  rw [advance_end]
  exact diff_zero _ _

open scoped ZeroObject
variable [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]

def dualMap : rightMaps k (obj f) T ⟶ dualFiber k T f 0 :=
  rightCone k T f ≫ sectionFlags k T f 0

def dualInverse : dualFiber k T f 0 ⟶ rightMaps k (obj f) T :=
  compareFlags k T f 0 ≫ rightInverse k T f

def bridge : dualFiber k T f 0 ⊗ I ⟶ rightFiber k T f :=
  (compareFlags k T f 0 ▷ I) ≫ (rightReverse k T f).hom

theorem bridge_start :
    endpoint _ 0 ≫ bridge k T f = dualInverse k T f ≫ rightCone k T f := by
  rw [bridge,← Category.assoc,show endpoint _ 0 ≫ (compareFlags k T f 0 ▷ I) =
    compareFlags k T f 0 ≫ endpoint _ 0 from rfl,Category.assoc,
    (rightReverse k T f).start,dualInverse,Category.assoc]

theorem bridge_end :
    endpoint _ 1 ≫ bridge k T f = compareFlags k T f 0 := by
  rw [bridge,← Category.assoc,show endpoint _ 1 ≫ (compareFlags k T f 0 ▷ I) =
    compareFlags k T f 0 ≫ endpoint _ 1 from rfl,Category.assoc,
    (rightReverse k T f).finish,Category.comp_id]

def dualReverse : dualFiber k T f 0 ⊗ I ⟶ dualFiber k T f 0 where
  app s a := realizePair (n := s.unop.len) k T f ((bridge k T f).app s a).down
    (restore (Z := 0) k T f a.1 a.2.down) 0
  naturality r s ψ := by
    funext a
    let x : (dualFiber k T f 0) _⦋r.unop.len⦌ := a.1
    let η := arr ψ.unop
    let y := ((bridge k T f).app r a).down
    have h : ((bridge k T f).app s ((dualFiber k T f 0 ⊗ I).map ψ a)).down =
        Family.reindex η y := congrArg ULift.down (congrFun ((bridge k T f).naturality ψ) a)
    change realizePair k T f ((bridge k T f).app s ((dualFiber k T f 0 ⊗ I).map ψ a)).down
        (restore k T f ((dualFiber k T f 0).map η.op x) (η ≫ a.2.down)) 0 =
      (dualFiber k T f 0).map η.op (realizePair k T f y (restore k T f x a.2.down) 0)
    rw [h]
    exact (realize_pull k T f y _ 0 η _ (restore_pull k T f x a.2.down η)).symm

theorem dualReverse_start :
    endpoint _ 0 ≫ dualReverse k T f = dualInverse k T f ≫ dualMap k T f := by
  rw [dualMap,← Category.assoc,← bridge_start]
  apply NatTrans.ext
  funext s x
  let y := ((bridge k T f).app s (x,clock s 0)).down
  change realizePair (n := s.unop.len) k T f y
    (restore (Z := 0) k T f x (SimplexCategory.const _ _ 0)) 0 =
    realizePair k T f y (noExtra k G T _) 0
  rw [restore_start]

theorem dualReverse_end :
    endpoint _ 1 ≫ dualReverse k T f = 𝟙 _ := by
  apply NatTrans.ext
  funext s x
  let a : (dualFiber k T f 0) _⦋s.unop.len⦌ := x
  have e : ((bridge k T f).app s (x,clock s 1)).down = endpointFamily k T f a :=
    congrArg ULift.down (congrFun (NatTrans.congr_app (bridge_end k T f) s) x)
  change realizePair (n := s.unop.len) k T f ((bridge k T f).app s (x,clock s 1)).down
    (restore k T f a (SimplexCategory.const _ _ 1)) 0 = a
  rw [e,restore_end]
  exact deformPair_start k T f a (isZero_zero _)

theorem dualReverse_over :
    dualReverse k T f ≫ compareFlags k T f 0 ≫ rightBase k T f =
      hold _ ≫ compareFlags k T f 0 ≫ rightBase k T f := by
  have h : dualReverse k T f ≫ compareFlags k T f 0 = bridge k T f := by
    apply NatTrans.ext
    funext s x
    apply ULift.ext
    exact endpoint_realize (n := s.unop.len) k T f _ _ 0
  rw [← Category.assoc,h,bridge,Category.assoc,(rightReverse k T f).over]
  rfl

def comparison : fixed k T f 0 ⟶ rightFiber k T f :=
  (reflect k T f 0).hom ≫ compareFlags k T f 0

def squareMap : rightMaps k (obj f) T ⟶ fixed k T f 0 :=
  dualMap k T f ≫ (reflect k T f 0).inv

def squareInverse : fixed k T f 0 ⟶ rightMaps k (obj f) T :=
  (reflect k T f 0).hom ≫ dualInverse k T f

theorem squareMap_comparison : squareMap k T f ≫ comparison k T f = rightCone k T f := by
  rw [squareMap,comparison,Category.assoc,Iso.inv_hom_id_assoc,dualMap,Category.assoc,
    section_comparison,Category.comp_id]

theorem squareMap_inverse : squareMap k T f ≫ squareInverse k T f = 𝟙 _ := by
  change squareMap k T f ≫ (reflect k T f 0).hom ≫ compareFlags k T f 0 ≫ rightInverse k T f = _
  rw [← Category.assoc (reflect k T f 0).hom,← Category.assoc]
  exact (congrArg (fun m => m ≫ rightInverse k T f) (squareMap_comparison k T f)).trans
    (right_retraction k T f)

theorem squareMap_over :
    squareMap k T f ≫ comparison k T f ≫ rightBase k T f = rightPush k T (π f) := by
  rw [← Category.assoc,squareMap_comparison,right_base]

def squareReverse : OverHomotopy (comparison k T f ≫ rightBase k T f)
    (squareInverse k T f ≫ squareMap k T f) where
  hom := ((reflect k T f 0).hom ▷ I) ≫ dualReverse k T f ≫ (reflect k T f 0).inv
  start := by
    rw [← Category.assoc,show endpoint _ 0 ≫ ((reflect k T f 0).hom ▷ I) =
      (reflect k T f 0).hom ≫ endpoint _ 0 from rfl,Category.assoc,← Category.assoc (endpoint _ _),
      dualReverse_start,squareInverse,squareMap,Category.assoc,Category.assoc]
  finish := by
    rw [← Category.assoc,show endpoint _ 1 ≫ ((reflect k T f 0).hom ▷ I) =
      (reflect k T f 0).hom ≫ endpoint _ 1 from rfl,Category.assoc,← Category.assoc (endpoint _ _),
      dualReverse_end,Category.id_comp,Iso.hom_inv_id]
  over := by
    simp only [comparison,Category.assoc,Iso.inv_hom_id_assoc,dualReverse_over]
    rfl

end GLCFoundations.FiberCone.Cospan
