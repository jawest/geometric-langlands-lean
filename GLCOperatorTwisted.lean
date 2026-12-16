import GLCOperatorGluing
import GLCOperatorGauge
import GLCOperatorHalfDensity

/-!
# The twisted transition on the projective-line intersection

First change coordinates by inversion, then conjugate by the unit X^z
in the zero chart. The unit and its inverse come from the actual twist.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable (k : Type u) [Field k]
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)
local notation "p₀" => projection k Side.zero
local notation "p₁" => projection k Side.infinity

theorem chartScalar_top {W : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p] (a : Γ(W,⊤)) :
    chartScalar k p ⊤ a = (chartRing k p ⊤).symm a := by
  change (chartRing k p ⊤).symm (W.presheaf.map (𝟙 (op ⊤)) a) = _
  rw [W.presheaf.map_id]
  rfl

theorem zeroLaurent_power (z : ℤ) :
    zeroLaurent k (chartScalar k p₀ ⊤ (power k z)) = LaurentPolynomial.T z := by
  rw [chartScalar_top]
  change Twist.coeff k (chartRing k p₀ ⊤ ((chartRing k p₀ ⊤).symm (power k z))) = _
  rw [RingEquiv.apply_symm_apply, power, RingEquiv.apply_symm_apply]

variable [CharZero k] (z : ℤ)

def twistedIso (n : ℕ) : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) :=
  inversionIso k n ≪≫ gaugeIso k p₀ (power k z) (power k (-z)) (power_inv k z) n

theorem twistedIso_app (U : (W₀).Opens) {n : ℕ} (x : PullSections k p₁ U n) :
    (twistedIso k z n).hom.val.app (op U) x =
      gaugeOn k p₀ U (power k z) (power k (-z))
        (cross k _ _ (sameBase_projections k) U x) := rfl

theorem twistedIso_res {U V : (W₀).Opens} (f : V ⟶ U) {n : ℕ}
    (x : PullSections k p₁ U n) :
    ((pull p₀).obj (level k n)).val.map f.op ((twistedIso k z n).hom.val.app (op U) x) =
      (twistedIso k z n).hom.val.app (op V) (((pull p₁).obj (level k n)).val.map f.op x) :=
  (PresheafOfModules.naturality_apply (twistedIso k z n).hom.val f.op x).symm

theorem twistedIso_compose (U : (W₀).Opens) {i j : ℕ}
    (x : PullSections k p₁ U i) (y : PullSections k p₁ U j) :
    (twistedIso k z (i+j)).hom.val.app (op U) (pullCompose k p₁ U x y) =
      pullCompose k p₀ U ((twistedIso k z i).hom.val.app (op U) x)
        ((twistedIso k z j).hom.val.app (op U) y) := by
  rw [twistedIso_app, cross_compose, gaugeOn_compose k _ _ _ _ (power_inv k z),
    twistedIso_app, twistedIso_app]

theorem twistedIso_inclusion {i j : ℕ} (h : i ≤ j) :
    (pull p₁).map (inclusion k h) ≫ (twistedIso k z j).hom =
      (twistedIso k z i).hom ≫ (pull p₀).map (inclusion k h) := by
  simp only [twistedIso, Iso.trans_hom]
  rw [← Category.assoc, inversionIso_inclusion, Category.assoc, gaugeIso_inclusion,
    Category.assoc]

/-- The sheaf isomorphism restricts on the entire intersection to the
previously verified operator conjugation by f ↦ X^z f(X⁻¹). -/
theorem twistedIso_laurent {n : ℕ} (x : PullSections k p₁ ⊤ n) :
    (readLaurent k p₀ (zeroLaurent k) n ((twistedIso k z n).hom.val.app (op ⊤) x)).val =
      GLCLaurent.twistConj k z (readLaurent k p₁ (infinityLaurent k) n x).val := by
  rw [twistedIso_app, readLaurent_gauge, zeroLaurent_power, zeroLaurent_power,
    GLCLaurent.twistConj_eq, ← readLaurent_cross]
  rfl

def infinityDerivative : PullSections k p₁ ⊤ 1 :=
  (readLaurent k p₁ (infinityLaurent k) 1).symm
    ⟨(GLCLaurent.deriv k).toLinearMap, (GLCPrincipal.laurent_order k 1 _).mpr
      (GLCLaurent.order_deriv k)⟩

theorem twistedIso_deriv :
    (readLaurent k p₀ (zeroLaurent k) 1
      ((twistedIso k z 1).hom.val.app (op ⊤) (infinityDerivative k))).val =
      -(GLCLaurent.mult k (LaurentPolynomial.T 2) * (GLCLaurent.deriv k).toLinearMap)
        + z • GLCLaurent.mult k (LaurentPolynomial.T 1) := by
  rw [twistedIso_laurent, infinityDerivative, Equiv.apply_symm_apply]
  exact GLCLaurent.twistConj_deriv k z

open GLCSchemeModuleComposition Equalizer Charts
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "ι₀" => Equalizer.inclusion k

/-- The sheaf of order at most n on the twist with transition X^z. -/
def twistedLevel (n : ℕ) : (model k).Modules :=
  projectiveLevel k n (twistedIso k z n)

def twistedZero (n : ℕ) : (pull j₀).obj (twistedLevel k z n) ≅ level k n :=
  zeroChart k n (twistedIso k z n)

def twistedInfinity (n : ℕ) : (pull j₁).obj (twistedLevel k z n) ≅ level k n :=
  infinityChart k n (twistedIso k z n)

theorem twisted_transition (n : ℕ) :
    (onOverlap j₁ p₁ ι₀ (intersection k).w.symm (twistedInfinity k z n)).inv ≫
      (onOverlap j₀ p₀ ι₀ rfl (twistedZero k z n)).hom = (twistedIso k z n).hom :=
  projective_transition k n (twistedIso k z n)

private theorem boundary_square {X Y Z : Scheme.{u}} (j : Y ⟶ Z) (p : X ⟶ Y)
    (i : X ⟶ Z) (h : p ≫ j = i) {M M' : Y.Modules} {N N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (t : (pull p).obj M ⟶ N) (t' : (pull p).obj M' ⟶ N')
    (e : (pull p).map f ≫ t' = t ≫ g) :
    (push j).map f ≫ boundary j p i h M' N' t' =
      boundary j p i h M N t ≫ (push i).map g := by
  subst i
  have he := congrArg ((schemeAdj p).homEquiv _ _) e
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at he
  simp only [boundary, pushCompIso, Iso.refl_inv, NatTrans.id_app, eqToHom_refl, Category.comp_id]
  exact (Functor.map_comp (push j) _ _).symm.trans
    ((congrArg (push j).map he).trans (Functor.map_comp (push j) _ _))

variable {i j : ℕ} (hij : i ≤ j)

private theorem twisted_compatible (hij : i ≤ j) :
    (zeroProjection k i (twistedIso k z i) ≫ (push j₀).map (inclusion k hij)) ≫
        zeroBoundary k j =
      (infinityProjection k i (twistedIso k z i) ≫ (push j₁).map (inclusion k hij)) ≫
        infinityBoundary k j (twistedIso k z j) := by
  unfold zeroBoundary infinityBoundary
  rw [Category.assoc, Category.assoc,
    boundary_square j₀ p₀ ι₀ rfl _ ((pull p₀).map (inclusion k hij)) (𝟙 _) _ (by simp),
    boundary_square j₁ p₁ ι₀ _ _ _ _ _ (twistedIso_inclusion k z hij),
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (push ι₀).map ((pull p₀).map (inclusion k hij)))
    (matching k i (twistedIso k z i)).w

def twistedInclusion : twistedLevel k z i ⟶ twistedLevel k z j :=
  (matching k j (twistedIso k z j)).lift _ _ (twisted_compatible k z hij)

theorem twistedInclusion_zero (hij : i ≤ j) :
    twistedInclusion k z hij ≫ zeroProjection k j (twistedIso k z j) =
      zeroProjection k i (twistedIso k z i) ≫ (push j₀).map (inclusion k hij) :=
  (matching k j (twistedIso k z j)).lift_fst _ _ (twisted_compatible k z hij)

theorem twistedInclusion_infinity (hij : i ≤ j) :
    twistedInclusion k z hij ≫ infinityProjection k j (twistedIso k z j) =
      infinityProjection k i (twistedIso k z i) ≫ (push j₁).map (inclusion k hij) :=
  (matching k j (twistedIso k z j)).lift_snd _ _ (twisted_compatible k z hij)

end
end GLCOperatorSheaf
