import GLCAmitsurRefineMap

/-! The upper endpoint certifies boundedness. Origin changes use the retained integer Hom complex, independently of the cutoff comparison. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong
namespace GLCAmitsurRefine
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}

variable (B : Type u) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

/-- A common-origin comparison at any sufficiently low source cut. -/
def identify (X Y : ZCh A) (a N b k d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) (hb : b+d+1 ≤ a) (hk : k ≤ a) (ht : k ≤ b) :
    (linearHomComplex A X Y).homology d ≅ (words B X Y b k).homology d := by
  haveI := upper X b N
  haveI := window_at X Y b a d hb
  haveI := compare_at (tail X b) Y B a N k d (projective X b p) hk (by omega)
  haveI : QuasiIsoAt (toWords B X Y a b k hk) d := by unfold toWords; infer_instance
  haveI := (quasiIsoAt_iff_isIso_homologyMap (toWords B X Y a b k hk) d).mp this
  exact asIso (homologyMap (toWords B X Y a b k hk) d)

theorem upper_independent (X Y : ZCh A) (a N M b k d : ℤ)
    [Y.IsStrictlyGE a] [X.IsStrictlyLE N] [X.IsStrictlyLE M]
    (p : ∀ i, Projective (X.X i)) (hb : b+d+1 ≤ a) (hk : k ≤ a) (ht : k ≤ b) :
    identify B X Y a N b k d p hb hk ht = identify B X Y a M b k d p hb hk ht := by
  apply Iso.ext
  rfl

/-- A different common origin only changes the signed translation on
the retained tail. This comparison works in every degree on that tail. -/
def translate (X Y : ZCh A) (a N b k d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) (hk : k ≤ a) (ht : k ≤ b) :
    (linearHomComplex A (tail X b) Y).homology d ≅ (words B X Y b k).homology d := by
  letI := lower X b
  letI := upper X b N
  letI := shiftLower (tail X b) b k ht
  letI := shiftLower Y a k hk
  letI := shiftUpper (tail X b) N k
  haveI : QuasiIso (forward ((tail X b)⟦k⟧) (Y⟦k⟧) B) :=
    GLCAmitsurUnsplit.forward_quasi B ⟨_, ‹((tail X b)⟦k⟧).IsStrictlyGE 0›⟩
      ⟨_, ‹(Y⟦k⟧).IsStrictlyGE 0›⟩ (N-k) (fun i => projective X b p (i+k))
  let φ := GLCAmitsurWindow.compare (tail X b) Y B a k hk
  haveI : QuasiIso φ := by unfold φ GLCAmitsurWindow.compare; infer_instance
  haveI := (quasiIsoAt_iff_isIso_homologyMap φ d).mp (by infer_instance)
  exact asIso (homologyMap φ d)

def origin (X Y : ZCh A) (a N b k l d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) (hk : k ≤ a) (ht : k ≤ b) (hl : l ≤ a) (hu : l ≤ b) :
    (words B X Y b k).homology d ≅ (words B X Y b l).homology d :=
  (translate B X Y a N b k d p hk ht).symm ≪≫ translate B X Y a N b l d p hl hu

theorem origin_trans (X Y : ZCh A) (a N b k l r d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) (hk : k ≤ a) (ht : k ≤ b) (hl : l ≤ a) (hu : l ≤ b)
    (hr : r ≤ a) (hv : r ≤ b) :
    origin B X Y a N b k l d p hk ht hl hu ≪≫ origin B X Y a N b l r d p hl hu hr hv =
      origin B X Y a N b k r d p hk ht hr hv := by
  apply Iso.ext
  simp [origin]

theorem origin_square (X Y : ZCh A) (a N b k l d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) (hk : k ≤ a) (ht : k ≤ b) (hl : l ≤ a) (hu : l ≤ b) :
    homologyMap (toWords B X Y a b k hk) d ≫ (origin B X Y a N b k l d p hk ht hl hu).hom =
      homologyMap (toWords B X Y a b l hl) d := by
  unfold toWords
  rw [homologyMap_comp,homologyMap_comp,Category.assoc]
  change _ ≫ (translate B X Y a N b k d p hk ht).hom ≫
    (translate B X Y a N b k d p hk ht).inv ≫ (translate B X Y a N b l d p hl hu).hom =
    _ ≫ (translate B X Y a N b l d p hl hu).hom
  rw [Iso.hom_inv_id_assoc]

theorem change_H (f : U ⟶ X) (g : Y ⟶ V)
    (a a' M b c k l d : ℤ) [Y.IsStrictlyGE a] [V.IsStrictlyGE a'] [U.IsStrictlyLE M]
    (p : ∀ i, Projective (U.X i)) (h : b ≤ c) (hk : k ≤ a) (hk' : k ≤ a')
    (ht : k ≤ c) (hl : l ≤ a') (hu : l ≤ c) :
    homologyMap (toWords B X Y a b k hk) d ≫ homologyMap (move B f g h k) d ≫
        (origin B U V a' M c k l d p hk' ht hl hu).hom =
      homologyMap (action f g) d ≫ homologyMap (toWords B U V a' c l hl) d := by
  rw [← Category.assoc,natural_H B f g h a a' k d hk hk',Category.assoc,origin_square]

theorem finite_hom (X Y : ZCh A) (a N d : ℤ) [Y.IsStrictlyGE a] [X.IsStrictlyLE N]
    (p : ∀ i, Projective (X.X i)) :
    (finiteIso X Y B a N d p).hom =
      homologyMap (toWords B X Y a (a-d-1) (min a (a-d-1)) (min_le_left _ _)) d := rfl

theorem finite_natural (f : U ⟶ X) (g : Y ⟶ V) (a a' N M d : ℤ) (h : a ≤ a')
    [Y.IsStrictlyGE a] [V.IsStrictlyGE a'] [X.IsStrictlyLE N] [U.IsStrictlyLE M]
    (p : ∀ i, Projective (X.X i)) (q : ∀ i, Projective (U.X i)) :
    (finiteIso X Y B a N d p).hom ≫
      homologyMap (move B f g (show a-d-1 ≤ a'-d-1 by omega) (min a (a-d-1))) d ≫
      (origin B U V a' M (a'-d-1) (min a (a-d-1)) (min a' (a'-d-1)) d q
        (by omega) (by omega) (min_le_left _ _) (min_le_right _ _)).hom =
      homologyMap (action f g) d ≫ (finiteIso U V B a' M d q).hom := by
  rw [finite_hom,finite_hom]
  exact change_H B f g a a' M (a-d-1) (a'-d-1) (min a (a-d-1)) (min a' (a'-d-1)) d q (by omega) (min_le_left _ _)
    (by omega) (by omega) (min_le_left _ _) (min_le_right _ _)

/-- At a shared origin the actual tensor-stage restriction is the transition
between the two comparisons. Upper bounds can be chosen independently. -/
theorem refine_cut (X Y : ZCh A) (a N M b c k d : ℤ)
    [Y.IsStrictlyGE a] [X.IsStrictlyLE N] [X.IsStrictlyLE M]
    (p : ∀ i, Projective (X.X i)) (h : b ≤ c) (hc : c+d+1 ≤ a)
    (hk : k ≤ a) (ht : k ≤ b) :
    (identify B X Y a N b k d p (by omega) hk ht).hom ≫
      homologyMap (move B (𝟙 X) (𝟙 Y) h k) d =
        (identify B X Y a M c k d p hc hk (ht.trans h)).hom := by
  have e := natural_H B (𝟙 X) (𝟙 Y) h a a k d hk hk
  rw [action,precompose_id,postcompose_id,Category.id_comp,homologyMap_id,Category.id_comp] at e
  exact e

theorem lower_independent (X Y : ZCh A) (a a' N M d : ℤ) (h : a ≤ a')
    [Y.IsStrictlyGE a] [Y.IsStrictlyGE a'] [X.IsStrictlyLE N] [X.IsStrictlyLE M]
    (p : ∀ i, Projective (X.X i)) :
    (finiteIso X Y B a N d p).hom ≫
      homologyMap (move B (𝟙 X) (𝟙 Y) (show a-d-1 ≤ a'-d-1 by omega) (min a (a-d-1))) d ≫
      (origin B X Y a' M (a'-d-1) (min a (a-d-1)) (min a' (a'-d-1)) d p
        (by omega) (by omega) (min_le_left _ _) (min_le_right _ _)).hom =
      (finiteIso X Y B a' M d p).hom := by
  have e := finite_natural B (𝟙 X) (𝟙 Y) a a' N M d h p p
  rw [action,precompose_id,postcompose_id,Category.id_comp,homologyMap_id,Category.id_comp] at e
  exact e

end GLCAmitsurRefine
