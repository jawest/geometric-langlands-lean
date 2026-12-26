import GLCAmitsurWindowRead

/-! Every semilinear word column restricts. Zero extension on the generator rows inverts restriction on the three terms. No flatness is used. -/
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

open Simplicial GLCAmitsurCohomologyRows GLCAmitsurLong
open GLCAmitsurNaturalityTriple GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar GLCAmitsurCanonicalFunctor
open GLCAmitsurBarTwo GLCAmitsurCanonicalCosimplicial
variable (B : Type u) [CommRing B] [Algebra A B]

abbrev restrictWord (b k : ℤ) :
    wordProduct (X⟦k⟧) (Y⟦k⟧) B ⟶ wordProduct ((tail X b)⟦k⟧) (Y⟦k⟧) B :=
  productChange (restrict ((ι X b)⟦k⟧')) (restrict (𝟙 (Y⟦k⟧))) B

theorem row_eq (b k d : ℤ) (x : productPart B (portion (X⟦k⟧)) (portion (Y⟦k⟧)) d)
    (i j : SimplexCategory) (w : Word i j) (m n : ℕ) :
    readRows (actL (restrict ((ι X b)⟦k⟧')) (restrict (𝟙 (Y⟦k⟧))) B x.val) i j w m n =
      incl X b (m+k) ≫ readRows x.val i j w m n := by
  have eid : (tensorMap B (restrict (𝟙 (Y⟦k⟧))) j).f n =
      𝟙 ((stage B (portion (Y⟦k⟧)) j).X n) := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro t y
    rfl
  rw [read_act]
  change incl X b (m+k) ≫ readRows x.val i j w m n ≫
    (tensorMap B (restrict (𝟙 (Y⟦k⟧))) j).f n = _
  rw [eid,Category.comp_id]

theorem dead (a k : ℤ) [Y.IsStrictlyGE a] (j : SimplexCategory) (n : ℕ)
    (h : (n:ℤ)+k < a) : IsZero ((stage B (portion (Y⟦k⟧)) j).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro t y
  have z : 𝟙 (Y.X (n+k)) = 0 := (Y.isZero_of_isStrictlyGE a _ h).eq_of_src _ _
  have e := ConcreteCategory.congr_hom z y
  change y = 0 at e
  subst y
  simp

theorem word_iso (a b k d : ℤ) [Y.IsStrictlyGE a] (h : b+d ≤ a) :
    IsIso ((restrictWord X Y B b k).f d) := by
  let L := portion (X⟦k⟧)
  let M := portion ((tail X b)⟦k⟧)
  let T := portion (Y⟦k⟧)
  let f := restrict ((ι X b)⟦k⟧')
  let g := restrict (𝟙 (Y⟦k⟧))
  haveI : Mono ((restrictWord X Y B b k).f d) := by
    rw [ModuleCat.mono_iff_injective]
    intro x y e
    change productPart B L T d at x y
    have t := congrArg (fun z : productPart B M T d => readRows z.val) e
    change readRows (actL f g B x.val) = readRows (actL f g B y.val) at t
    apply Subtype.ext
    rw [← extend_read (show Admissible d x.val from x.property).1,
        ← extend_read (show Admissible d y.val from y.property).1]
    apply congrArg (fun z : Rows B L T => extendRows z)
    funext i j w m n
    by_cases u : b ≤ (m:ℤ)+k
    · have r := congrArg (fun z : Rows B M T => z i j w m n) t
      dsimp only [f,g] at r
      rw [row_eq X Y B b k d x,row_eq X Y B b k d y] at r
      have c := congrArg (fun z => take X b (m+k) ≫ z) r
      dsimp only at c
      rw [← Category.assoc,take_incl X b _ u,Category.id_comp,
        ← Category.assoc,take_incl X b _ u,Category.id_comp] at c
      exact c
    · by_cases v : (m:ℤ)+(d-len w) = n
      · exact (dead Y B a k j n (by omega)).eq_of_tgt _ _
      · exact ((read_ok x.property).2 i j w m n v).trans
          ((read_ok y.property).2 i j w m n v).symm
  haveI : Epi ((restrictWord X Y B b k).f d) := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    change productPart B M T d at y
    let z : Rows B L T := fun i j w m n => take X b (m+k) ≫ readRows y.val i j w m n
    have hz : Admissible d (extendRows z) := by
      apply extend_ok
      · intro i j w hw
        funext m n
        simp only [z,(read_ok y.property).1 i hw,Pi.zero_apply,comp_zero]
      · intro i j w m n e
        simp only [z,(read_ok y.property).2 i j w m n e,comp_zero]
    let x : productPart B L T d := ⟨extendRows z,hz⟩
    refine ⟨x,?_⟩
    apply Subtype.ext
    change actL f g B x.val = y.val
    rw [← extend_read (act_legal f g hz.1),← extend_read (show Admissible d y.val from y.property).1]
    apply congrArg (fun z : Rows B M T => extendRows z)
    change readRows (actL (restrict ((ι X b)⟦k⟧')) (restrict (𝟙 (Y⟦k⟧))) B x.val) = readRows y.val
    funext i j w m n
    rw [row_eq X Y B b k d x]
    change incl X b _ ≫ readRows (extendRows z) i j w m n = _
    rw [read_extend]
    change incl X b _ ≫ (take X b (m+k) ≫ readRows y.val i j w m n) = _
    rw [← Category.assoc,incl_take]
    exact Category.id_comp _
  exact isIso_of_mono_of_epi _

end GLCAmitsurWindow
