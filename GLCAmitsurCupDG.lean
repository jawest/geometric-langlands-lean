import GLCAmitsurCupCompare
import GLCAmitsurDGMap

/-! Identify the transferred cochain formula using the actual
back and forward maps whose inverse Dold–Kan images define the
previous simplicial product. -/
open CategoryTheory Simplicial
namespace GLCAmitsurCup
open GLCAmitsurWord
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}



open GLCAmitsurDG GLCAmitsurRoof GLCAmitsurLong CochainComplex.HomComplex
variable {L M T : ZCh A}

theorem matrix_comp [M.IsStrictlyGE 0] {p q : ℤ} (g : Cochain M T p) (f : Cochain L M q) :
    (matrix (f.comp g (add_comm q p))).val = dot q (matrix f).val (matrix g).val := by
  funext m n
  by_cases h : (m:ℤ)+(p+q) = n
  · rw [entry _ _ _ h,dot]
    by_cases e : 0 ≤ (m:ℤ)+q
    · rw [entry f m _ (by omega),entry g _ n (by omega)]
      exact Cochain.comp_v f g _ m (↑(m+q).toNat) n (by omega) (by omega)
    · have u : (matrix f).val m (m+q).toNat = 0 := (matrix f).property m _ (by omega)
      rw [u,Limits.zero_comp,Cochain.comp_v f g _ m ((m:ℤ)+q) n rfl (by omega),
        (M.isZero_of_isStrictlyGE 0 ((m:ℤ)+q) (by omega)).eq_of_tgt (f.v _ _ _) 0,
        Limits.zero_comp]
  · have u : Supported (p+q) (dot q (matrix f).val (matrix g).val) :=
      dot_support q (matrix f).property (matrix g).property
    exact ((matrix _).property m n h).trans (u m n h).symm

attribute [local instance] read_iso
variable (ε : B →ₗ[A] A) (L M T : ZCh A) [L.IsStrictlyGE 0] [M.IsStrictlyGE 0] [T.IsStrictlyGE 0]

theorem back_read (q : ℤ) (x : productPart B (portion L) (portion M) q) :
    matrix (show Cochain L M q from ((back L M ε).f q).hom x) =
      ((projection (portion L) (portion M) ε).f q).hom x := by
  have h : back L M ε ≫ GLCAmitsurDG.read L M = projection (portion L) (portion M) ε := by
    rw [back,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom h q)) x

theorem transferred_dg {p q : ℤ} (y : productPart B (portion M) (portion T) p)
    (x : productPart B (portion L) (portion M) q) :
    let f : Cochain L M q := ((back L M ε).f q).hom x
    let g : Cochain M T p := ((back M T ε).f p).hom y
    transferred ε q y.val x.val =
      (((forward L T B).f (p+q)).hom (f.comp g (add_comm q p))).val := by
  intro f g
  change transferred ε q y.val x.val = liftV B (matrix (f.comp g _)).val
  rw [matrix_comp]
  unfold f g
  rw [back_read,back_read]
  exact via_projection ε y x

end
end GLCAmitsurCup
