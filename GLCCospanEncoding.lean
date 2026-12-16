import GLCCospanResidual

/-! # Encoding a family of squares by a map and two lifted corrections -/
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
  [HasHomotopyCofiber f]
variable {S J : SSet.{u}} {t : SimplexCategoryᵒᵖ} {n m : ℕ}

@[ext] structure Recording (S : SSet.{u}) where
  armMap : S ⟶ underlying (mappingModule k T F)
  L : S ⊗ I ⟶ underlying (mappingModule k T G)
  R : S ⊗ I ⟶ underlying (mappingModule k T G)
  start : endpoint _ 0 ≫ L = endpoint _ 0 ≫ R
  left : endpoint _ 1 ≫ L = armMap ≫ underlyingMap (FiberCone.push k T f)
  right : endpoint _ 1 ≫ R = zeroOn _ _

@[ext] structure Channels (S : SSet.{u}) where
  main : S ⟶ underlying (mappingModule k T (obj f))
  w : S ⊗ I ⟶ PathExtension.space (linearHomComplex k T G)
  v : S ⊗ I ⟶ PathExtension.space (linearHomComplex k T G)

variable {k T f}
namespace Channels
variable (c : Channels k T f S)
def pull (p : J ⟶ S) : Channels k T f J :=
  ⟨p ≫ c.main,(p ▷ I) ≫ c.w,(p ▷ I) ≫ c.v⟩

def armMap := c.main ≫ underlyingMap (FiberCone.push k T (π f))
def R := c.v ≫ underlyingMap (EndpointPath.projection (linearHomComplex k T G))
def L := sumFilm (mappingModule k T G) (sumFilm (mappingModule k T G)
  (c.w ≫ underlyingMap (EndpointPath.projection (linearHomComplex k T G)))
  ((c.main ▷ I) ≫ FiberCone.whisker k T f)) c.R
end Channels

namespace Recording
variable (r : Recording k T f S)

def pull (p : J ⟶ S) : Recording k T f J where
  armMap := p ≫ r.armMap
  L := (p ▷ I) ≫ r.L
  R := (p ▷ I) ≫ r.R
  start := congrArg (p ≫ ·) r.start
  left := congrArg (p ≫ ·) r.left
  right := congrArg (p ≫ ·) r.right

def delta := diff (mappingModule k T G) r.L r.R
omit [HasHomotopyCofiber f] in
theorem delta_start : endpoint _ 0 ≫ r.delta = zeroOn _ _ := by
  rw [delta,pre_diff,r.start,diff_self]
omit [HasHomotopyCofiber f] in
theorem delta_end : endpoint _ 1 ≫ r.delta = r.armMap ≫ underlyingMap (FiberCone.push k T f) := by
  rw [delta,pre_diff,r.left,r.right,diff_zero]

def point : S ⟶ endpointFiber k T f :=
  toFiber _ r.armMap (pack _ r.delta r.delta_start) (by rw [pack_last,delta_end])

omit [HasHomotopyCofiber f] in
theorem point_arm : r.point ≫ pullback.fst _ _ = r.armMap := toFiber_fst _ _ _ _
omit [HasHomotopyCofiber f] in
theorem point_movie : (r.point ▷ I) ≫ observe k T f = r.delta := by
  rw [observe,← run_pre,← Category.assoc,point,toFiber_snd,pack_incl,run_transpose]

omit [HasHomotopyCofiber f] in
theorem point_unique (u : S ⟶ endpointFiber k T f)
    (a : u ≫ pullback.fst _ _ = r.armMap) (h : (u ▷ I) ≫ observe k T f = r.delta) :
    r.point = u := by
  apply pullback.hom_ext
  · rw [point_arm,a]
  apply based_ext
  rw [Category.assoc,Category.assoc,run_pre,run_pre]
  exact r.point_movie.trans h.symm

def encode : Channels k T f S :=
  ⟨r.point ≫ endpointInverse k T f,(r.point ▷ I) ≫ residual k T f,ConeTrack.Lift.extra (linearHomComplex k T G) r.R⟩

theorem encode_pull (p : J ⟶ S) : (r.pull p).encode = r.encode.pull p := by
  have e : (r.pull p).point = p ≫ r.point := by
    apply point_unique
    · rw [Category.assoc,point_arm]; rfl
    rw [comp_whiskerRight,Category.assoc,point_movie]
    rfl
  dsimp only [encode,Channels.pull]
  rw [e]
  exact Channels.ext rfl rfl (ConeTrack.Lift.extra_natural _ r.R p).symm

theorem encode_arm : r.encode.armMap = r.armMap := by
  dsimp only [Channels.armMap,encode]
  rw [Category.assoc,endpointInverse_fst,point_arm]

theorem encode_right : r.encode.R = r.R := ConeTrack.Lift.extra_project _ _ r.right

theorem encode_left : r.encode.L = r.L := by
  rw [Channels.L,encode_right]
  have h : r.encode.w ≫ underlyingMap (EndpointPath.projection (linearHomComplex k T G)) =
      diff (mappingModule k T G) r.delta ((r.encode.main ▷ I) ≫ FiberCone.whisker k T f) := by
    dsimp only [encode]
    rw [Category.assoc,residual_project,pre_diff,point_movie]
    rfl
  rw [h]
  apply NatTrans.ext
  funext t a
  exact (congrArg (fun x : (mappingModule k T G).obj t => x + (show (mappingModule k T G).obj t from r.R.app t a))
    (sub_add_cancel (show (mappingModule k T G).obj t from r.delta.app t a)
      (show (mappingModule k T G).obj t from ((r.encode.main ▷ I) ≫ FiberCone.whisker k T f).app t a))).trans
    (sub_add_cancel (show (mappingModule k T G).obj t from r.L.app t a)
      (show (mappingModule k T G).obj t from r.R.app t a))

theorem encode_w (i : Fin 2) : endpoint _ i ≫ r.encode.w =
    zeroOn (PathExtension.paths (linearHomComplex k T G)) _ := by
  change r.point ≫ endpoint _ i ≫ residual k T f = _
  rw [residual_edge]
  rfl

theorem encode_v : endpoint _ 1 ≫ r.encode.v =
    zeroOn (PathExtension.paths (linearHomComplex k T G)) _ := ConeTrack.Lift.extra_end _ _

theorem encode_post (a : S ⟶ underlying (mappingModule k T (obj f)))
    (ha : r.armMap = a ≫ underlyingMap (FiberCone.push k T (π f)))
    (hl : r.L = (a ▷ I) ≫ FiberCone.whisker k T f) (hr : r.R = zeroOn _ _) :
    r.encode = ⟨a,zeroOn _ _,zeroOn _ _⟩ := by
  have e : r.point = a ≫ coneMap k T f := by
    apply point_unique
    · rw [Category.assoc,coneMap_fst,ha]
    rw [comp_whiskerRight,Category.assoc,observe_whisker,delta,hr,diff_zero,hl]
  apply Channels.ext <;> dsimp only [encode]
  · rw [e,Category.assoc,coneMap_inverse,Category.comp_id]
  · rw [e,comp_whiskerRight,Category.assoc,residual_image]
    rfl
  exact ConeTrack.Lift.extra_zero (linearHomComplex k T G) _ (𝟙 S) hr

end Recording
end GLCFoundations.FiberCone.Cospan.Terminal
