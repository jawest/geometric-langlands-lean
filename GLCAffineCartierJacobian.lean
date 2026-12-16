import GLCAffineCartierFraction

/-!
# The scalar coordinate derivation in the two overlap frames

The Laurent coordinate is X. The infinity coordinate is Y = X⁻¹.
In the dY frame the first chart coefficient is multiplied by −X².
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial GLCAffineOperator
open GLCSchemeModulePullback
namespace GLCAffineCartier.Forms
open Regular Geometry Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

abbrev functions (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

section
variable {R : Type u} [CommRing R] {p : ℕ} [NeZero p] (d : Operator R p R)
local notation "A" => Spec (CommRingCat.of R)

theorem sum_rule (U : (A).Opens) (a b : Γ(A, U)) :
    derive d U (a + b) = derive d U a + derive d U b :=
  Subtype.ext (funext fun q => d.add q.1.asIdeal.primeCompl
    (Algebra.linearMap R (Localization.AtPrime q.1.asIdeal)) (a.1 q) (b.1 q))

def scalarAction : SectionOp (functions A) where
  app U := AddMonoidHom.mk' (derive d U) (sum_rule d U)
  res i a := derive_res d i a

theorem product_rule (h : ∀ a b, d.op (a * b) = d.op a * b + a * d.op b)
    (U : (A).Opens) (a b : Γ(A, U)) :
    derive d U (a * b) = derive d U a * b + a * derive d U b := by
  apply Subtype.ext
  funext q
  exact local_leibniz (T := Localization.AtPrime q.1.asIdeal) d d q.1.asIdeal.primeCompl
    (Algebra.linearMap R (Localization.AtPrime q.1.asIdeal)) h (a.1 q) (b.1 q)

end

private theorem comap_poly {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (U : (Spec (.of R)).Opens) (b : R) :
    let g := Spec.map (CommRingCat.ofHom φ)
    g.app U (StructureSheaf.toOpen R U b) = StructureSheaf.toOpen S (g ⁻¹ᵁ U) (φ b) :=
  by
    intro g
    apply Subtype.ext
    funext q
    exact Localization.localRingHom_to_map (q.1.asIdeal.comap φ) q.1.asIdeal φ rfl b

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "W" => Spec (CommRingCat.of (AwayX k))

abbrev reg (U : (W).Opens) : B →+* Γ(W, U) := (StructureSheaf.toOpen B U).hom

def laurent : Operator B p B where
  op := (derivAwayX k).toLinearMap.toAddMonoidHom
  power a b := by
    change derivAwayX k (a ^ p * b) = a ^ p • derivAwayX k b
    rw [Derivation.leibniz, power_closed, smul_zero, add_zero]

private theorem chain (φ : k[X] →+* B) (r : B)
    (h : ∀ f, φ (derivative f) = r * derivAwayX k (φ f)) (U : (line k).Opens)
    (a : Γ(line k, U)) :
    let g := Spec.map (CommRingCat.ofHom φ)
    g.app U (derive (scalar k p) U a) =
      reg k (g ⁻¹ᵁ U) r * derive (laurent k p) (g ⁻¹ᵁ U) (g.app U a) := by
  intro g
  let V := g ⁻¹ᵁ U
  let t := reg k V r
  let d := fun x => g.app U (derive (scalar k p) U x)
  let e := fun x => t * derive (laurent k p) V (g.app U x)
  have hd : Rule (g.app U).hom d := by
    constructor
    · intro a b
      unfold d
      rw [derive_add, map_add]
    · intro a b
      change g.app U (derive (scalar k p) U (a * b)) = g.app U b * d a + g.app U a * d b
      unfold d
      rw [derive_mul, map_add, map_mul, map_mul, mul_comm _ (g.app U b)]
  have hl : ∀ a b, (laurent k p).op (a * b) =
      (laurent k p).op a * b + a * (laurent k p).op b :=
    (GLCAmitsurConnection.regular (derivAwayX k)).leibniz
  have he : Rule (g.app U).hom e := by
    constructor
    · intro a b
      unfold e
      rw [map_add, sum_rule, mul_add]
    · intro a b
      change t * derive (laurent k p) V (g.app U (a * b)) = g.app U b * e a + g.app U a * e b
      unfold e
      rw [map_mul, product_rule _ hl]
      ring
  have hn (f : k[X]) : d (poly U f) = e (poly U f) := by
    have hn' (b : k[X]) : g.app U (poly U b) = reg k V (φ b) := comap_poly φ U b
    have ha (b : k[X]) : derive (scalar k p) U (poly U b) = poly U (derivative b) :=
      derive_toOpen (scalar k p) U b
    have hb (b : B) : derive (laurent k p) V (reg k V b) = reg k V (derivAwayX k b) :=
      derive_toOpen (laurent k p) V b
    unfold d e t
    rw [ha, hn', hn', hb, h, map_mul]
  exact fraction_ext (poly U) (fraction U) (g.app U).hom d e hd he (fun a => hn (C a)) (hn X) a

theorem zero_rule (U : (line k).Opens) (a : Γ(line k, U)) :
    (zeroMap k).app U (derive (scalar k p) U a) =
      derive (laurent k p) (zeroMap k ⁻¹ᵁ U) ((zeroMap k).app U a) := by
  have h := chain k p j 1 (fun f => by rw [one_mul, derivAwayX_apply_polynomial]) U a
  dsimp only at h
  rw [map_one, one_mul] at h
  exact h

theorem infinity_rule (U : (line k).Opens) (a : Γ(line k, U)) :
    (infinityMap k).app U (derive (scalar k p) U a) =
      reg k (infinityMap k ⁻¹ᵁ U) (factor k) *
        derive (laurent k p) (infinityMap k ⁻¹ᵁ U) ((infinityMap k).app U a) := by
  apply chain k p ((inversion k).comp j) (factor k) _ U a
  intro f
  rw [RingHom.comp_apply, ← derivAwayX_apply_polynomial, inversion_derivative,
    RingHom.comp_apply, factor, map_neg, map_pow]

end
end GLCAffineCartier.Forms
