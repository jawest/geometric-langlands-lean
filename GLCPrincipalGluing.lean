import GLCPrincipalCoefficients
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Gluing a fixed order of differential operators on the principal basis

For R = k[X,1/g], a family of basic opens D(a) covers Spec R when
its generators span the unit ideal. Compare operators on D(ab) and
glue the n+1 coefficients using the structure ring equalizer theorem.
-/

namespace GLCPrincipal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

open Localization (Away)
open IsLocalization.Away (awayToAwayLeft awayToAwayRight)

variable (k R : Type u) [Field k] [CommRing R] [Algebra (Polynomial k) R]

/-- The scalar map from the first piece to the intersection. -/
def firstMap (a b : R) : Away a →ₐ[Polynomial k] Away (a*b) :=
  AlgHom.restrictScalars (Polynomial k) (show Away a →ₐ[R] Away (a*b) from
    { toRingHom := awayToAwayRight a b
      commutes' := IsLocalization.Away.awayToAwayRight_eq a b })

/-- The scalar map from the second piece to the intersection. -/
def secondMap (a b : R) : Away b →ₐ[Polynomial k] Away (a*b) :=
  AlgHom.restrictScalars (Polynomial k) (show Away b →ₐ[R] Away (a*b) from
    { toRingHom := awayToAwayLeft b a
      commutes' := IsLocalization.Away.awayToAwayLeft_eq b a })

variable (g : Polynomial k) [IsLocalization.Away g R]

/-- A basic open inside D(g) may be cut out by a fraction a. Clear
the denominator to apply the polynomial restriction theorem. -/
def denominator (a : R) : Polynomial k := g * (IsLocalization.Away.sec g a).1

local instance pieceLocalization (a : R) :
    IsLocalization.Away (denominator k R g a) (Away a) := by
  let p := (IsLocalization.Away.sec g a).1
  have ha : Associated a (algebraMap (Polynomial k) R p) := by
    obtain ⟨u,hu⟩ := (IsLocalization.Away.algebraMap_isUnit g (S := R)).pow
      (IsLocalization.Away.sec g a).2
    refine ⟨u, ?_⟩
    rw [hu, ← map_pow]
    exact IsLocalization.Away.sec_spec g a
  letI : IsLocalization.Away (algebraMap (Polynomial k) R p) (Away a) :=
    IsLocalization.Away.of_associated ha
  exact IsLocalization.Away.mul' R (Away a) g p

variable [CharZero k] [Algebra k R] [IsScalarTower k (Polynomial k) R]

def toPiece (a : R) (n : ℕ) : orderLe k R n →ₗ[k] orderLe k (Away a) n :=
  boundMap k R g (Away a) (denominator k R g a) (IsScalarTower.toAlgHom (Polynomial k) R _) n

def fromFirst (a b : R) (n : ℕ) : orderLe k (Away a) n →ₗ[k] orderLe k (Away (a*b)) n :=
  boundMap k (Away a) (denominator k R g a) (Away (a*b)) (denominator k R g (a*b))
    (firstMap k R a b) n

def fromSecond (a b : R) (n : ℕ) : orderLe k (Away b) n →ₗ[k] orderLe k (Away (a*b)) n :=
  boundMap k (Away b) (denominator k R g b) (Away (a*b)) (denominator k R g (a*b))
    (secondMap k R a b) n

theorem coeff_toPiece (a : R) {n : ℕ} (F : orderLe k R n) (j : ℕ) :
    coeff k (Away a) (toPiece k R g a n F).val j = algebraMap R (Away a) (coeff k R F.val j) :=
  coeff_boundMap k R g _ (denominator k R g a) (IsScalarTower.toAlgHom (Polynomial k) R _) F j

theorem coeff_first (a b : R) {n : ℕ} (F : orderLe k (Away a) n) (j : ℕ) :
    coeff k (Away (a*b)) (fromFirst k R g a b n F).val j =
      awayToAwayRight a b (coeff k (Away a) F.val j) :=
  coeff_boundMap k _ (denominator k R g a) _ (denominator k R g (a*b)) (firstMap k R a b) F j

theorem coeff_second (a b : R) {n : ℕ} (G : orderLe k (Away b) n) (j : ℕ) :
    coeff k (Away (a*b)) (fromSecond k R g a b n G).val j =
      awayToAwayLeft b a (coeff k (Away b) G.val j) :=
  coeff_boundMap k _ (denominator k R g b) _ (denominator k R g (a*b)) (secondMap k R a b) G j

theorem first_piece (a b : R) {n : ℕ} (F : orderLe k R n) :
    fromFirst k R g a b n (toPiece k R g a n F) = toPiece k R g (a*b) n F := by
  apply coeff_ext k _ (denominator k R g (a*b))
  intro j
  rw [coeff_first, coeff_toPiece, coeff_toPiece, IsLocalization.Away.awayToAwayRight_eq]

theorem second_piece (a b : R) {n : ℕ} (F : orderLe k R n) :
    fromSecond k R g a b n (toPiece k R g b n F) = toPiece k R g (a*b) n F := by
  apply coeff_ext k _ (denominator k R g (a*b))
  intro j
  rw [coeff_second, coeff_toPiece, coeff_toPiece, IsLocalization.Away.awayToAwayLeft_eq]

theorem toPiece_compose (a : R) {i j : ℕ} (F : orderLe k R i) (G : orderLe k R j) :
    toPiece k R g a (i+j) (composeBound k R F G) =
      composeBound k (Away a) (toPiece k R g a i F) (toPiece k R g a j G) := by
  unfold toPiece
  rw [boundMap_compose]

variable (s : Set R)

/-- Equalizer of the two restrictions, inside the product of bounded operator spaces. -/
def matching (n : ℕ) : Submodule k ((a : s) → orderLe k (Away a.val) n) where
  carrier F := ∀ a b : s, fromFirst k R g a.val b.val n (F a) =
    fromSecond k R g a.val b.val n (F b)
  zero_mem' := fun a b => by simp
  add_mem' := by
    intro F G hf hg a b
    simp only [Pi.add_apply, map_add, hf a b, hg a b]
  smul_mem' := by
    intro c F hf a b
    simp only [Pi.smul_apply, map_smul, hf a b]

/-- Local composition preserves agreement on pairwise intersections. -/
def matchingCompose {i j : ℕ} (F : matching k R g s i) (G : matching k R g s j) :
    matching k R g s (i+j) := by
  refine ⟨fun a => composeBound k _ (F.val a) (G.val a), ?_⟩
  intro a b
  have hf := F.property a b
  have hg := G.property a b
  unfold fromFirst fromSecond at hf hg ⊢
  rw [boundMap_compose, boundMap_compose, hf, hg]

def pieces (n : ℕ) : orderLe k R n →ₗ[k] matching k R g s n where
  toFun F := ⟨fun a => toPiece k R g a.val n F, fun a b =>
    (first_piece k R g a.val b.val F).trans (second_piece k R g a.val b.val F).symm⟩
  map_add' F G := Subtype.ext (funext fun a => map_add (toPiece k R g a.val _) F G)
  map_smul' c F := Subtype.ext (funext fun a => map_smul (toPiece k R g a.val _) c F)

theorem pieces_compose {i j : ℕ} (F : orderLe k R i) (G : orderLe k R j) :
    pieces k R g s (i+j) (composeBound k R F G) =
      matchingCompose k R g s (pieces k R g s i F) (pieces k R g s j G) :=
  Subtype.ext (funext fun a => toPiece_compose k R g a.val F G)

theorem glue_unique (hs : Ideal.span s = ⊤) (n : ℕ) (F : matching k R g s n) :
    ∃! G : orderLe k R n, pieces k R g s n G = F := by
  have H (j : Fin (n+1)) : ∃! r : R, ∀ a : s,
      algebraMap R (Away a.val) r = coeff k _ (F.val a).val j.val := by
    apply Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs
    intro a b
    rw [← coeff_first k R g, ← coeff_second k R g, F.property a b]
  choose c hc using fun j => (H j).exists
  refine ⟨assemble k R g n c, ?_, ?_⟩
  · apply Subtype.ext
    funext a
    apply coeff_ext k _ (denominator k R g a.val)
    intro j
    change coeff k _ (toPiece k R g a.val n _).val j.val = _
    rw [coeff_toPiece, coeff_assemble, hc]
  · intro G he
    apply coeff_ext k R g
    intro j
    rw [coeff_assemble]
    apply (H j).unique _ (hc j)
    intro a
    rw [← coeff_toPiece k R g a.val]
    change coeff k _ ((pieces k R g s n G).val a).val j.val = _
    rw [he]

/-- Principal-basis sheaf condition at a fixed order, for covers of Spec R = D(g). -/
def coverEquiv (cover : (⨆ a ∈ s, PrimeSpectrum.basicOpen a) = ⊤) (n : ℕ) :
    orderLe k R n ≃ₗ[k] matching k R g s n :=
  LinearEquiv.ofBijective (pieces k R g s n) (by
    have H := glue_unique k R g s (PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp cover) n
    exact ⟨fun _ _ e => (H _).unique e rfl, fun F => (H F).exists⟩)

theorem glue_compose (cover : (⨆ a ∈ s, PrimeSpectrum.basicOpen a) = ⊤) {i j : ℕ}
    (F : matching k R g s i) (G : matching k R g s j) :
    (coverEquiv k R g s cover (i+j)).symm (matchingCompose k R g s F G) =
      composeBound k R ((coverEquiv k R g s cover i).symm F)
        ((coverEquiv k R g s cover j).symm G) := by
  apply (coverEquiv k R g s cover (i+j)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((pieces_compose k R g s _ _).trans (congrArg₂ (matchingCompose k R g s)
    ((coverEquiv k R g s cover i).apply_symm_apply F)
    ((coverEquiv k R g s cover j).apply_symm_apply G))).symm

/-- Assemble directly from functions on an individual member of the cover. -/
def localOperator (a : R) (n : ℕ) (c : Fin (n+1) → Away a) : orderLe k (Away a) n :=
  assemble k (Away a) (denominator k R g a) n c

theorem toPiece_assemble (a : R) (n : ℕ) (c : Fin (n+1) → R) :
    toPiece k R g a n (assemble k R g n c) =
      localOperator k R g a n (fun j => algebraMap R (Away a) (c j)) := by
  apply coeff_ext k _ (denominator k R g a)
  intro j
  rw [coeff_toPiece, coeff_assemble, localOperator, coeff_assemble]

end
end GLCPrincipal
