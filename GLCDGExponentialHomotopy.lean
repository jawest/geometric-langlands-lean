import GLCDGExponentialEdge
import Mathlib.Algebra.Homology.Homotopy

open Polynomial CategoryTheory HomologicalComplex
namespace GLCJet.DGExponential
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
local notation "x" => (X : P)
local notation "V" => (ModuleCat.of ℚ P)

def m (r : P) : V ⟶ V := ModuleCat.ofHom (multiply r)

theorem frame_comm (r : P) : CommSq (m r) d d (m r) := by
  constructor
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  change x^2*(r*p) = r*(x^2*p)
  ring

def U (r : P) : Cplx ⟶ Cplx :=
  mkHomFromDouble step distinct
    (m r ≫ (doubleXIso₀ d step).inv)
    (m r ≫ (doubleXIso₁ d step distinct).inv)
    (by
      dsimp only [Cplx]
      rw [double_d _ _ distinct, Category.assoc, Iso.inv_hom_id_assoc]
      exact (frame_comm r).w_assoc _)
    (by
      intro j _
      dsimp only [Cplx]
      rw [double_d_eq_zero₀ _ _ _ _ distinct.symm, Limits.comp_zero])

def H (i j : ℤ) : Cplx.X i ⟶ Cplx.X j :=
  if hi : i = 0 then
    if hj : j = -1 then
      eqToHom (by rw [hi]; rfl) ≫ (doubleXIso₁ d step distinct).hom ≫
        m (-1) ≫ (doubleXIso₀ d step).inv ≫ eqToHom (by rw [hj]; rfl)
    else 0
  else 0

private theorem H_edge : H 0 (-1) =
    (doubleXIso₁ d step distinct).hom ≫ m (-1) ≫ (doubleXIso₀ d step).inv := by
  simp [H]

private theorem prev_minus_zero : prevD (-1) H = 0 := by
  change H (-1) _ ≫ _ = 0
  simp [H,distinct]

private theorem next_zero_zero : dNext 0 H = 0 := by
  change (double d step).d 0 _ ≫ H _ 0 = 0
  simp [double_d_eq_zero₀ _ _ _ _ distinct.symm]

private theorem rel_defect (a b : P) (hab : a*b = 1 - x^2) :
    m a ≫ m b = m (-x^2) + 𝟙 V := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  change b*(a*p) = -(x^2)*p+p
  calc
    _ = a*b*p := by ring
    _ = _ := by rw [hab]; ring

private theorem hd₀ : d ≫ m (-1) = m (-x^2) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  change (-1:P)*(x^2*p)= -(x^2)*p
  ring

private theorem hd₁ : m (-1) ≫ d = m (-x^2) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
  change x^2*((-1:P)*p)= -(x^2)*p
  ring

def Hcert (a b : P) (hab : a*b = 1 - x^2) : Homotopy (U a ≫ U b) (𝟙 Cplx) where
  hom := H
  zero i j h := by
    by_cases hi : i = 0
    · by_cases hj : j = -1
      · subst i; subst j; exact (h step).elim
      · simp [H,hi,hj]
    · simp [H,hi]
  comm i := by
    by_cases hm : i = -1
    · subst i
      rw [dNext_eq H step, H_edge, prev_minus_zero, add_zero,
        HomologicalComplex.comp_f, HomologicalComplex.id_f]
      simp only [U,mkHomFromDouble_f₀,Category.assoc,Iso.inv_hom_id_assoc]
      rw [show Cplx.d (-1) 0 = _ from double_d d step distinct]
      simp only [Category.assoc,Iso.inv_hom_id_assoc]
      rw [← Category.assoc d, hd₀]
      rw [← Category.assoc (m a), rel_defect a b hab, Preadditive.add_comp, Category.id_comp,
        Preadditive.comp_add, Iso.hom_inv_id]
    · by_cases hz : i = 0
      · subst i
        rw [next_zero_zero, zero_add, prevD_eq H step, H_edge,
          HomologicalComplex.comp_f, HomologicalComplex.id_f]
        simp only [U,mkHomFromDouble_f₁,Category.assoc,Iso.inv_hom_id_assoc]
        rw [show Cplx.d (-1) 0 = _ from double_d d step distinct]
        simp only [Category.assoc,Iso.inv_hom_id_assoc]
        rw [← Category.assoc (m (-1)), hd₁]
        rw [← Category.assoc (m a), rel_defect a b hab, Preadditive.add_comp, Category.id_comp,
          Preadditive.comp_add, Iso.hom_inv_id]
      · exact (isZero_double_X d step i hm hz).eq_of_src _ _

def frameHomotopyEquiv : HomotopyEquiv Cplx Cplx where
  hom := U (1+x)
  inv := U (1-x)
  homotopyHomInvId := Hcert _ _ (by ring)
  homotopyInvHomId := Hcert _ _ (by ring)

end
end GLCJet.DGExponential
