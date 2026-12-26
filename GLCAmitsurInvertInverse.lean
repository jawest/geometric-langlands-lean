import GLCAmitsurInvertTrack
import GLCAmitsurInvertWhisker

/-! Turn bounded projective quasi-isomorphisms into intrinsic enriched
equivalences, with both inverse homotopies and their based whiskerings. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurInvert
variable {A : Type u} [CommRing A]
open GLCAmitsurOrdinary CochainComplex.HomComplex

open HomologicalComplex DerivedCategory GLCDKFree
open GLCAmitsurOrdinary (represented)
attribute [local instance] HasDerivedCategory.standard

section
variable {I : Type v} (C : DgModel.{u,u,v} A I) (i j k : I)

/-- Inverse data for a fixed vertex. The two edges start at the units. -/
structure Inverse (x : V C i j) where
  back : V C j i
  left : (space C i i) _⦋1⦌
  right : (space C j j) _⦋1⦌
  left₀ : ((space C i i).δ 0).hom left = multiply C i j i back x
  left₁ : ((space C i i).δ 1).hom left = identitySimplex C i 0
  right₀ : ((space C j j).δ 0).hom right = multiply C j i j x back
  right₁ : ((space C j j).δ 1).hom right = identitySimplex C j 0

variable {x : V C i j} (d : Inverse C i j x)

include d in
theorem pre_inverse :
    deforms (pre C j i k d.back ≫ pre C i j k x) ∧
    deforms (pre C i j k x ≫ pre C j i k d.back) :=
  ⟨pre_moves C i j k x d.back d.left d.left₁ d.left₀,
    pre_moves C j i k d.back x d.right d.right₁ d.right₀⟩

include d in
theorem post_inverse :
    deforms (post C k i j x ≫ post C k j i d.back) ∧
    deforms (post C k j i d.back ≫ post C k i j x) :=
  ⟨post_moves C i j k x d.back d.left d.left₁ d.left₀,
    post_moves C j i k d.back x d.right d.right₁ d.right₀⟩

end

variable (B : Type u) [CommRing B] [Algebra A B] (E F : Objects A)

def ofTracks (f : E.val ⟶ F.val) (g : F.val ⟶ E.val)
    (h : Homotopy (f ≫ g) (𝟙 _)) (l : Homotopy (g ≫ f) (𝟙 _)) :
    Inverse (model A B) E.val F.val (represented B E F f) where
  back := represented B F E g
  left := path B E E h
  right := path B F F l
  left₀ := (path_finish B E E h).trans (product B E F E f g).symm
  left₁ := (path_start B E E h).trans (unit B E)
  right₀ := (path_finish B F F l).trans (product B F E F g f).symm
  right₁ := (path_start B F F l).trans (unit B F)

/-- Both homotopies come from bounded projective detection. -/
def chainInverse (b : ℤ) [E.val.IsStrictlyLE b] (p : ∀ i, Projective (E.val.X i))
    (c : ℤ) [F.val.IsStrictlyLE c] (q : ∀ i, Projective (F.val.X i))
    (f : E.val ⟶ F.val) [QuasiIso f] :
    {g : F.val ⟶ E.val // Nonempty (Homotopy (f ≫ g) (𝟙 _)) ∧
      Nonempty (Homotopy (g ≫ f) (𝟙 _))} := by
  let r := GLCBoundedProjective.represented c q (inv (Q.map f))
  refine ⟨r.choose, (GLCBoundedProjective.detected b p _ _).mp ?_,
    (GLCBoundedProjective.detected c q _ _).mp ?_⟩
  · rw [Q.map_comp,r.choose_spec,IsIso.hom_inv_id,Q.map_id]
  · rw [Q.map_comp,r.choose_spec,IsIso.inv_hom_id,Q.map_id]

def invert (b : ℤ) [E.val.IsStrictlyLE b] (p : ∀ i, Projective (E.val.X i))
    (c : ℤ) [F.val.IsStrictlyLE c] (q : ∀ i, Projective (F.val.X i))
    (f : E.val ⟶ F.val) [QuasiIso f] :
    Inverse (model A B) E.val F.val (represented B E F f) :=
  let d := chainInverse E F b p c q f
  ofTracks B E F f d.val d.property.1.some d.property.2.some

end GLCAmitsurInvert
