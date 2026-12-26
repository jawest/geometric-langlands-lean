import GLCJetTriangle

/-! Splice two rectangles by exchanging the middle pair of directional steps. -/
namespace GLCJet.Triangle
open OneVariable Rectangle Translation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1300
variable {k B R : Type} [CommRing k] [CommRing B] [Algebra k B] [Algebra ℚ B]
variable [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]

theorem splice (d e : Derivation k B B) (U V : Matrix m m B)
    (comm : Function.Commute d e) (flat : mixed d e U V = 0)
    (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    {s t u v : R} (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I) (hv : v ∈ I)
    (mid : g = taylorHom e (taylorHom d f n s (nil hi hs)) n t (nil hi ht))
    (xx : taylorHom d (taylorHom d f n s (nil hi hs)) n u (nil hi hu) =
      taylorHom d f n (s+u) (nil hi (I.add_mem hs hu))) :
    eval d e U V n f s t * eval d e U V n g u v = eval d e U V n f (s+u) (t+v) := by
  let F := taylorHom d f n s (nil hi hs)
  rw [factor d e U V I n hi f hs ht,factor d e U V I n hi g hu hv,
    factor d e U V I n hi f (I.add_mem hs hu) (I.add_mem ht hv),mid,
    ← endpoint_square d e comm F n n (nil hi hu) (nil hi ht),
    mul_assoc,← mul_assoc (sumAt (terms e V) n F t),
    ← transport_square d e U V comm flat F n n (nil hi hu) (nil hi ht),
    mul_assoc (sumAt (terms d U) n F u),← mul_assoc,
    one_axis d U I n hi f hs hu,one_axis e V I n hi _ ht hv,xx]

variable (k B)
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]
local notation "dx" => axis k B 0
local notation "dy" => axis k B 1
local notation "x" => coordinate k B 0
local notation "y" => coordinate k B 1

theorem hop (i : Fin 2) (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥)
    (f g : B →+* R) {s : R} (hs : s ∈ I)
    (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (close : ∀ b, Ideal.Quotient.mk I (f b) = Ideal.Quotient.mk I (g b))
    (fixed : ∀ j, j ≠ i → f (coordinate k B j) = g (coordinate k B j))
    (step : g (coordinate k B i) - f (coordinate k B i) = s) :
    g = taylorHom (axis k B i) f n s (nil hi hs) := by
  subst s
  exact axis_endpoint k B i I n hi f g base (fun b => Ideal.Quotient.eq.mp (close b).symm) fixed

theorem compose (U V : Matrix m m B) (flat : mixed dx dy U V = 0)
    (I : Ideal R) (n : ℕ) (hi : I^(n+1) = ⊥) (f g : B →+* R)
    (base : ∀ r, f (algebraMap k B r) = g (algebraMap k B r))
    (close : ∀ b, g b - f b ∈ I) {u v : R} (hu : u ∈ I) (hv : v ∈ I) :
    eval dx dy U V n f (g x - f x) (g y - f y) * eval dx dy U V n g u v =
      eval dx dy U V n f (g x - f x + u) (g y - f y + v) := by
  let s := g x - f x
  have hs : s ∈ I := close _
  let F := taylorHom dx f n s (nil hi hs)
  let G := taylorHom dx F n u (nil hi hu)
  have Fx : F x = f x + s := expansion_coord dx f n s (nil hi hs) (by simp [axis_coordinate])
  have Fy : F y = f y := constant dx f n s (by simp [axis_coordinate])
  have Fb (r : k) : F (algebraMap k B r) = f (algebraMap k B r) :=
    constant dx f n s (Derivation.map_algebraMap dx r)
  have Fq (b : B) : Ideal.Quotient.mk I (F b) = Ideal.Quotient.mk I (f b) :=
    expansion_mod dx I f n hs b
  apply splice dx dy U V (axis_commute k B) flat I n hi f g hs (close y) hu hv
  · refine hop k B 1 I n hi F g (close y) (fun r => (Fb r).trans (base r))
      (fun b => (Fq b).trans (Ideal.Quotient.eq.mpr (close b)).symm) ?_ ?_
    · intro j h
      rw [show j = 0 by omega,Fx]
      unfold s
      abel
    · rw [Fy]
  · refine hop k B 0 I n hi f G (I.add_mem hs hu) ?_ ?_ ?_ ?_
    · intro r
      exact ((constant dx F n u (Derivation.map_algebraMap dx r)).trans (Fb r)).symm
    · intro b
      exact ((expansion_mod dx I F n hu b).trans (Fq b)).symm
    · intro j h
      rw [show j = 1 by omega]
      exact ((constant dx F n u (by simp [axis_coordinate] : dx y = 0)).trans Fy).symm
    · have Gx : G x = F x + u := expansion_coord dx F n u (nil hi hu) (by simp [axis_coordinate])
      rw [Gx,Fx]
      abel

end
end GLCJet.Triangle
