import GLCAmitsurWindowCompare

/-! Simultaneous changes of complexes and nested source cuts at a common origin. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong
namespace GLCAmitsurRefine
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}

variable {b c : ℤ}

theorem leg (f : U ⟶ X) (h : b ≤ c) (i : ℤ) :
    (incl U c i ≫ f.f i ≫ take X b i) ≫ incl X b i = incl U c i ≫ f.f i := by
  by_cases e : c ≤ i
  · rw [Category.assoc,Category.assoc,take_incl _ _ _ (h.trans e),Category.comp_id]
  · exact (off U c i (by omega)).eq_of_src _ _

def cutMap (f : U ⟶ X) (h : b ≤ c) : tail U c ⟶ tail X b where
  f i := incl U c i ≫ f.f i ≫ take X b i
  comm' := by
    intro i j _
    have z : (incl U c i ≫ f.f i ≫ take X b i) ≫ (tail X b).d i j ≫ incl X b j =
        (tail U c).d i j ≫ (incl U c j ≫ f.f j ≫ take X b j) ≫ incl X b j := by
      change _ ≫ (tail X b).d i j ≫ (ι X b).f j = _
      rw [← (ι X b).comm, ← Category.assoc]
      change (_ ≫ incl X b i) ≫ X.d i j = _
      rw [leg f h,leg f h,Category.assoc,f.comm,← Category.assoc]
      exact congrArg (fun z => z ≫ f.f j) ((ι U c).comm i j)
    rw [← Category.assoc,← Category.assoc] at z
    have e := congrArg (fun t => t ≫ take X b j) z
    simp only [Category.assoc,incl_take,Category.comp_id] at e
    exact e

theorem cut_square (f : U ⟶ X) (h : b ≤ c) :
    cutMap f h ≫ ι X b = ι U c ≫ f := by
  apply HomologicalComplex.hom_ext
  exact leg f h

theorem shift_post (X : ZCh A) (g : Y ⟶ V) (k : ℤ) :
    bothShift X Y k ≫ postcompose (R:=A) (F:=X⟦k⟧) (g⟦k⟧') =
      postcompose (R:=A) (F:=X) g ≫ bothShift X V k := by
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Cochain X Y d at x
  change ((k*d).negOnePow • x.shift k).comp (Cochain.ofHom (g⟦k⟧')) (add_zero d) =
    (k*d).negOnePow • (x.comp (Cochain.ofHom g) (add_zero d)).shift k
  apply Cochain.ext
  intro i j h
  rw [Cochain.comp_v _ _ _ i j j h (add_zero _),Cochain.ofHom_v,
      Cochain.units_smul_v,Cochain.units_smul_v,Cochain.shift_v',Cochain.shift_v',
      Cochain.comp_v _ _ _ (i+k) (j+k) (j+k) (by omega) (add_zero _),
      Cochain.ofHom_v,Linear.units_smul_comp]
  rfl

abbrev action (f : U ⟶ X) (g : Y ⟶ V) :=
  precompose (R:=A) (G:=Y) f ≫ postcompose (F:=U) g

variable (B : Type u) [CommRing B] [Algebra A B]

abbrev words (X Y : ZCh A) (b k : ℤ) := wordProduct ((tail X b)⟦k⟧) (Y⟦k⟧) B

abbrev move (f : U ⟶ X) (g : Y ⟶ V) (h : b ≤ c) (k : ℤ) :
    words B X Y b k ⟶ words B U V c k :=
  productChange (restrict ((cutMap f h)⟦k⟧')) (restrict (g⟦k⟧')) B

abbrev toWords (X Y : ZCh A) (a b k : ℤ) [Y.IsStrictlyGE a] (hk : k ≤ a) :=
  restrictHom X Y b ≫ GLCAmitsurWindow.compare (tail X b) Y B a k hk

theorem natural (f : U ⟶ X) (g : Y ⟶ V) (h : b ≤ c)
    (a a' k : ℤ) [Y.IsStrictlyGE a] [V.IsStrictlyGE a'] (hk : k ≤ a) (hk' : k ≤ a') :
    toWords B X Y a b k hk ≫ move B f g h k =
      action f g ≫ toWords B U V a' c k hk' := by
  letI := shiftLower Y a k hk
  letI := shiftLower V a' k hk'
  unfold toWords restrictHom GLCAmitsurWindow.compare move action
  rw [Category.assoc,Category.assoc,← forward_natural,
    ← Category.assoc (bothShift _ _ _),← Category.assoc (bothShift _ _ _),
    shift_natural,Category.assoc _ (bothShift _ _ _),shift_post,
    ← Category.assoc (precompose (ι X b)),← Category.assoc (precompose (ι X b)),
    ← precompose_comp,cut_square,precompose_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (precompose (ι U c)) (postcompose g),precompose_postcompose,
    Category.assoc]

theorem natural_H (f : U ⟶ X) (g : Y ⟶ V) (h : b ≤ c)
    (a a' k d : ℤ) [Y.IsStrictlyGE a] [V.IsStrictlyGE a'] (hk : k ≤ a) (hk' : k ≤ a') :
    homologyMap (toWords B X Y a b k hk) d ≫ homologyMap (move B f g h k) d =
      homologyMap (action f g) d ≫ homologyMap (toWords B U V a' c k hk') d := by
  rw [← homologyMap_comp,natural B f g h a a' k hk hk',homologyMap_comp]

end GLCAmitsurRefine
