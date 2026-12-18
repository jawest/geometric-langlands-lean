import GLCSpencerDgExtension

/-! Conjugate the extended cochains by a frame change (s on the first generator, identity on the second). -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open CochainComplex.HomComplex
open GLC1.ProjectiveLine MatCup
variable {k R S : Type u} [Field k] [Ring R] [Algebra k R] [CommRing S] [Algebra k S]
  (μ : S →ₐ[k] R) (D : R)
variable {R' S' : Type u} [Ring R'] [Algebra k R'] [CommRing S'] [Algebra k S']
  (ρ : R →ₐ[k] R') (D' : R')

def pair (f g : Two.Hom k R' R') : End k D' 0 :=
  Cochain.ofHoms fun i => match i with
    | .ofNat 1 => ModuleCat.ofHom f
    | .ofNat 2 => ModuleCat.ofHom g
    | _ => 0

def conjugateBy (s t : Two.Hom k R' R') (z : Nonneg k D) : Nonneg k D' :=
  (pair D' (s.comp ((extend ρ (z.1.v 1 1 rfl).hom).comp t))
      (extend ρ (z.1.v 2 2 rfl).hom),
   up k D' ((extend ρ (z.2.v 1 2 rfl).hom).comp t))

theorem conjugate_lift (ν : S' →ₐ[k] R') (σ : S →ₐ[k] S')
    (h : ∀ p, ρ (μ p) = ν (σ p)) (s t : S') (hst : s*t = 1) (x : Local S) :
    conjugateBy D ρ D' (Two.twice k (rightD (ν s))) (Two.twice k (rightD (ν t))) (lift μ D x) =
      lift ν D' (x.1.map σ,t • x.2.map σ) := by
  have e := extend_matrix μ ρ ν σ h
  apply Prod.ext
  · apply ext0
    · change ModuleCat.ofHom ((Two.twice k (rightD (ν s))).comp
        ((extend ρ (matrix μ x.1)).comp (Two.twice k (rightD (ν t))))) =
        ModuleCat.ofHom (matrix ν (x.1.map σ))
      rw [e,input_frame,output_frame,smul_smul,hst,one_smul]
    · change ModuleCat.ofHom (extend ρ (matrix μ x.1)) = ModuleCat.ofHom (matrix ν (x.1.map σ))
      rw [e]
  · apply ext1
    change ModuleCat.ofHom ((extend ρ (-matrix μ x.2)).comp (Two.twice k (rightD (ν t)))) =
      ModuleCat.ofHom (-matrix ν (t • x.2.map σ))
    rw [extend_neg,e,LinearMap.neg_comp,input_frame]

end
end GLCSpencer.LocalDg
