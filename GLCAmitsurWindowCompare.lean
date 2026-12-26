import GLCAmitsurWindowWord

/-! A fixed origin k computes all degrees d with k+d+1 ≤ a. The word total here is the published nonnegative model at that origin. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurWindow
variable {A : Type u} [CommRing A]
variable (X Y : ZCh A)

open GLCAmitsurLong
variable (B : Type u) [CommRing B] [Algebra A B]

theorem word_at (a b k d : ℤ) [Y.IsStrictlyGE a] (h : b+d+1 ≤ a) :
    QuasiIsoAt (restrictWord X Y B b k) d :=
  three _ d fun e _ he => word_iso X Y B a b k e (by omega)

def compare (a k : ℤ) [Y.IsStrictlyGE a] (hk : k ≤ a) :
    linearHomComplex A X Y ⟶ wordProduct (X⟦k⟧) (Y⟦k⟧) B :=
  letI := shiftLower Y a k hk
  bothShift X Y k ≫ forward (X⟦k⟧) (Y⟦k⟧) B

theorem comparison_square (a b k : ℤ) [Y.IsStrictlyGE a] (hk : k ≤ a) :
    compare X Y B a k hk ≫ restrictWord X Y B b k =
      restrictHom X Y b ≫ compare (tail X b) Y B a k hk := by
  letI := shiftLower Y a k hk
  unfold compare restrictWord restrictHom
  rw [Category.assoc,← forward_natural,postcompose_id,Category.comp_id,
    ← Category.assoc,shift_natural,Category.assoc]

variable [Module.FaithfullyFlat A B]

/-- No lower bound on X. The published row argument only sees the
nonnegative portion of its translate and needs an upper bound there. -/
theorem compare_at (a N k d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) (hk : k ≤ a) (hd : k+d+1 ≤ a) :
    QuasiIsoAt (compare X Y B a k hk) d := by
  letI := shiftLower Y a k hk
  haveI := shiftUpper X N k
  haveI := read_at X Y a k d hk hd
  haveI : QuasiIso (inclusion (portion (X⟦k⟧)) (portion (Y⟦k⟧)) B) :=
    GLCAmitsurEfface.word_quasiIso
      (fun m => IsProjective.iff_projective.mpr (p ((m:ℤ)+k))) (N-k).toNat
      (fun m hm => (X⟦k⟧).isZero_of_isStrictlyLE (N-k) (m:ℤ) (by omega))
  unfold compare forward
  infer_instance

/-- Use the bounded source [a−d−1,N] and retain the target down to a.
The common origin is the smaller of the two lower bounds. -/
theorem finite_at (a N d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) :
    QuasiIsoAt (restrictHom X Y (a-d-1) ≫
      compare (tail X (a-d-1)) Y B a (min a (a-d-1)) (min_le_left _ _)) d := by
  rw [← comparison_square]
  haveI := word_at X Y B a (a-d-1) (min a (a-d-1)) d (by omega)
  haveI := compare_at X Y B a N (min a (a-d-1)) d p (min_le_left _ _) (by omega)
  infer_instance

def finiteIso (a N d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) :
    (linearHomComplex A X Y).homology d ≅
      (wordProduct ((tail X (a-d-1))⟦min a (a-d-1)⟧) (Y⟦min a (a-d-1)⟧) B).homology d :=
  let f := restrictHom X Y (a-d-1) ≫
    compare (tail X (a-d-1)) Y B a (min a (a-d-1)) (min_le_left _ _)
  letI : IsIso (homologyMap f d) :=
    (quasiIsoAt_iff_isIso_homologyMap f d).mp (finite_at X Y B a N d p)
  asIso (homologyMap f d)

/-- One fixed origin a−1 suffices for *all* homology of the good truncation.
This compares the original integer dg Hom to the translated word model. -/
theorem normalized (a N : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) :
    QuasiIso (Abelian.DoldKan.N.map ((DK A).map
      (compare X Y B a (a-1) (by omega)))) := by
  let f := compare X Y B a (a-1) (by omega)
  constructor
  intro n
  haveI : IsIso (homologyMap f (-(n:ℤ))) :=
    (quasiIsoAt_iff_isIso_homologyMap f _).mp
      (compare_at X Y B a N (a-1) (-(n:ℤ)) p (by omega) (by omega))
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : IsIso (homologyMap (Abelian.DoldKan.N.map ((DK A).map f)) n ≫
      (normal _ n).hom) := by
    rw [normal_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (normal _ n).hom

end GLCAmitsurWindow
