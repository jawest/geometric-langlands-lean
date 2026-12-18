import GLCSpectralTelStages

/-! # The signed cone of one minus the forward transition -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open Finsupp
variable (C : Data k V)

theorem gap_commute (f : Module.End k V) (h : ∀ x, f (C.T x) = C.T (f x))
    (x : Stages V) : gap C (each f x) = each f (gap C x) := by
  apply Finsupp.ext
  rintro (_|n)
  · rw [gap_zero,each_at,each_at,gap_zero]
  · rw [gap_succ,each_at,each_at,each_at,gap_succ,map_sub,h]

theorem gap_d (x : Stages V) : gap C (each C.δ x) = each C.δ (gap C x) :=
  gap_commute C C.δ C.commute x

def relation : Morph (stages C) (stages C) where
  f := gap C
  degree := gap_degree C
  chain := gap_d C
  linear := gap_commute C C.T (fun _ => rfl)

variable {A : Data k V} {B : Data k W} (f : Morph A B)

def cone : Data k (W × V) where
  gr j := (B.gr j).prod (A.gr (j+1))
  δ := {
    toFun p := (B.δ p.1 + f.f p.2,-A.δ p.2)
    map_add' := by intros; ext <;> simp <;> abel
    map_smul' := by intros; ext <;> simp [smul_add] }
  T := B.T.prodMap A.T
  up j p h := ⟨Submodule.add_mem _ (B.up _ _ h.1) (f.degree _ _ h.2),
    Submodule.neg_mem _ (A.up _ _ h.2)⟩
  two j p h := by
    refine ⟨B.two _ _ h.1,?_⟩
    rw [show j+2+1 = j+1+2 by omega]
    exact A.two _ _ h.2
  sq p := by
    change (B.δ (B.δ p.1 + f.f p.2) + f.f (-A.δ p.2), -A.δ (-A.δ p.2)) = (0,0)
    rw [map_add,B.sq,zero_add,map_neg,f.chain,add_neg_cancel,map_neg,A.sq,neg_zero,neg_zero]
  commute p := by
    change (B.δ (B.T p.1) + f.f (A.T p.2), -A.δ (A.T p.2)) =
      (B.T (B.δ p.1 + f.f p.2),A.T (-A.δ p.2))
    rw [map_add,map_neg,f.linear,B.commute,A.commute]

abbrev tel := cone (relation C)

theorem tel_d (y x : Stages V) :
    (tel C).δ (y,x) = (each C.δ y + gap C x,-each C.δ x) := rfl

theorem transition (n : ℕ) (v : V) :
    (tel C).δ (0,single n v) =
      (single n v - single (n+1) (C.T v),-single n (C.δ v)) := by
  rw [tel_d,map_zero,zero_add,gap_single,each_single]

def start : Morph C (tel C) where
  f := (lsingle 0).prod 0
  degree j x h := ⟨piece_single C 0 (by simpa),Submodule.zero_mem _⟩
  chain x := by
    change (single 0 (C.δ x),0) = (tel C).δ (single 0 x,0)
    rw [tel_d,each_single,map_zero,add_zero,map_zero,neg_zero]
  linear x := Prod.ext (each_single C.T 0 x).symm (map_zero (each C.T)).symm

end
end GLCSpectral.Koszul.Telescope
