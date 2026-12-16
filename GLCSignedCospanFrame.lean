import GLCSignedCospanLinear

/-! # Translate both paths by the right endpoint and pack both arms -/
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

variable {S J : SSet.{u}}

def offset (e : S ⟶ underlying (M k T Z)) : S ⊗ I ⟶ underlying (M k T F) :=
  (show S ⊗ I ⟶ S from {app := fun _ a => a.1, naturality := fun _ _ _ => rfl}) ≫
    e ≫ underlyingMap (FiberCone.push k T g)

@[ext] structure Frame (S : SSet.{u}) where
  l : S ⟶ underlying (M k T G)
  r : S ⟶ underlying (M k T Z)
  a : S ⊗ I ⟶ underlying (M k T F)
  b : S ⊗ I ⟶ underlying (M k T F)
  start : ∀ t x, a.app t (x,clock t 0) = b.app t (x,clock t 0)
  left : ∀ t x, a.app t (x,clock t 1) = res k T f t (l.app t x)
  right : ∀ t x, b.app t (x,clock t 1) = res k T g t (r.app t x)

variable {k T f g}
namespace Frame
variable (x : Frame k T f g S)
def pull (p : J ⟶ S) : Frame k T f g J :=
  ⟨p ≫ x.l,p ≫ x.r,(p ▷ I) ≫ x.a,(p ▷ I) ≫ x.b,
    fun t u => x.start t (p.app t u),fun t u => x.left t (p.app t u),
    fun t u => x.right t (p.app t u)⟩

def pack : Recording k T D S := by
  refine ⟨sumFilm (M k T (G ⊞ Z)) (x.l ≫ underlyingMap (FiberCone.push k T biprod.inl))
    (x.r ≫ underlyingMap (FiberCone.push k T biprod.inr)),diff _ x.a (offset k T g x.r),
    diff _ x.b (offset k T g x.r),?_,?_,?_⟩
  · apply NatTrans.ext
    funext t p
    exact congrArg (fun a : (M k T F).obj t => a - res k T g t (x.r.app t p)) (x.start t p)
  · apply NatTrans.ext
    funext t p
    change (show (M k T F).obj t from x.a.app t (p,clock t 1)) - res k T g t (x.r.app t p) =
      res k T D t (merge k T (x.l.app t p) (x.r.app t p))
    rw [x.left,signed_res,left_merge,right_merge]
  apply NatTrans.ext
  funext t p
  change (show (M k T F).obj t from x.b.app t (p,clock t 1)) - res k T g t (x.r.app t p) = 0
  rw [x.right,sub_self]

omit [HasHomotopyCofiber D] in
theorem pack_pull (p : J ⟶ S) : (x.pull p).pack = x.pack.pull p := rfl
end Frame

variable (c : Channels k T (signed f g) S)
def leftArm : S ⟶ underlying (M k T G) := c.armMap ≫ underlyingMap (FiberCone.push k T (biprod.fst : G ⊞ Z ⟶ G))
def rightArm : S ⟶ underlying (M k T Z) := c.armMap ≫ underlyingMap (FiberCone.push k T (biprod.snd : G ⊞ Z ⟶ Z))
def leftFilm := sumFilm _ c.L (offset k T g (rightArm c))
def rightFilm := sumFilm _ c.R (offset k T g (rightArm c))

variable (x : Frame k T f g S)
theorem leftArm_encode : leftArm x.pack.encode = x.l := by
  unfold leftArm
  rw [Recording.encode_arm]
  apply NatTrans.ext
  funext t p
  exact left_merge k T (x.l.app t p) (x.r.app t p)

theorem rightArm_encode : rightArm x.pack.encode = x.r := by
  unfold rightArm
  rw [Recording.encode_arm]
  apply NatTrans.ext
  funext t p
  exact right_merge k T (x.l.app t p) (x.r.app t p)

theorem leftFilm_encode : leftFilm x.pack.encode = x.a := by
  unfold leftFilm
  rw [Recording.encode_left,rightArm_encode]
  apply NatTrans.ext
  funext t p
  exact sub_add_cancel (show (M k T F).obj t from x.a.app t p) (res k T g t (x.r.app t p.1))

theorem rightFilm_encode : rightFilm x.pack.encode = x.b := by
  unfold rightFilm
  rw [Recording.encode_right,rightArm_encode]
  apply NatTrans.ext
  funext t p
  exact sub_add_cancel (show (M k T F).obj t from x.b.app t p) (res k T g t (x.r.app t p.1))

end GLCFoundations.SignedCospan
