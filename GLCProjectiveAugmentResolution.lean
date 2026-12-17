import GLCProjectiveAugmentTotal
import GLCProjectiveAugmentExact
import GLCProjectiveAugmentPairs

/-! The bounded resolution of a two-term abelian sheaf complex. Acyclicity is termwise for global sections. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

open scoped ZeroObject
variable (U V) (f : F ⟶ G)

def source := window (input (rows U V f))
def target := window (total (rows U V f))

def augmentation : source U V f ⟶ target U V f :=
  chain (includeRows (rows U V f))

theorem quasiIso (h : U ⊔ V = ⊤) : QuasiIso (augmentation U V f) :=
  quasi _ (row_exact _ h) (row_exact _ h)

theorem cut_meet (h : Below F U) : PairwiseLifts (cut (U ⊓ V) F) :=
  below_cut (fun _ _ a b => h _ _ (a.trans inf_le_left) (b.trans inf_le_left))

theorem terms_acyclic [NoetherianSpace X] (a : Below F U) (b : Below F V)
    (c : Below G U) (d : Below G V) (i : ℤ) :
    Acyclic ((target U V f).X i) := by
  apply acyclic_of_pairs
  match i with
  | .ofNat 0 => exact pairs_sum (below_cut a) (below_cut b)
  | .ofNat 1 =>
    exact pairs_sum (cut_meet U V a) (pairs_sum (below_cut c) (below_cut d))
  | .ofNat 2 => exact cut_meet U V c
  | .ofNat (_+3) | .negSucc _ => exact pairs_zero (isZero_zero _)

theorem bounded (i : ℤ) (hi : i < 0 ∨ 2 < i) : IsZero ((target U V f).X i) := by
  match i with
  | .ofNat 0 | .ofNat 1 | .ofNat 2 => exact absurd hi (by decide)
  | .ofNat (_+3) | .negSucc _ => exact isZero_zero _

end
end GLC1.ProjectiveLine.Cartier.Augmentation
