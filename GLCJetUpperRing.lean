import GLCJetInfiberGlue

/-! The upper point on the (1,X) chart. Only the product εX must vanish. -/
namespace GLCJet.Upper
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "sp" A:max => Spec (CommRingCat.of A)

-- Use the same ring and semiring projections for polynomials over the dual numbers.
attribute [local instance 2000] CommRing.toRing Ring.toSemiring

def relationIdeal : Ideal (Polynomial D) :=
  Ideal.span {Polynomial.C (ε : D) * Polynomial.X}

abbrev patchRing := Polynomial D ⧸ relationIdeal k
local notation "Q" => patchRing k
def q : Polynomial D →+* Q := Ideal.Quotient.mk _
def coeff : D →+* Q := (q k).comp Polynomial.C
def axisX : Q := q k Polynomial.X
def eta : Q := coeff k ε

theorem mixed : eta k * axisX k = 0 := by
  change q k (Polynomial.C ε) * q k Polynomial.X = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable {W : Type v} [CommRing W]

def descend (g : D →+* W) (z : W) (h : g ε * z = 0) : Q →+* W :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom g z) (by
    have e : relationIdeal k ≤ RingHom.ker (Polynomial.eval₂RingHom g z) := by
      rw [relationIdeal,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_mul]
      simpa only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X] using h
    exact fun _ ha => e ha)

theorem descend_coeff (g : D →+* W) (z : W) (h : g ε * z = 0) (a : D) :
    descend k g z h (coeff k a) = g a := Polynomial.eval₂_C g z

theorem descend_X (g : D →+* W) (z : W) (h : g ε * z = 0) :
    descend k g z h (axisX k) = z := Polynomial.eval₂_X g z

theorem patch_ext {p r : Q →+* W}
    (hc : ∀ a, p (coeff k a) = r (coeff k a)) (hx : p (axisX k) = r (axisX k)) :
    p = r := by
  apply Ideal.Quotient.ringHom_ext
  exact Polynomial.ringHom_ext hc hx

def planeMap : T →+* Q :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom ((coeff k).comp (algebraMap k D)) (axisX k)) (eta k)

theorem plane_x : planeMap k (x k) = axisX k := by
  simp [planeMap,x]

theorem plane_t : planeMap k (t k) = eta k := by simp [planeMap,t]

theorem plane_c (a : k) :
    planeMap k (algebraMap k T a) = coeff k (algebraMap k D a) := by
  change planeMap k (Polynomial.C (Polynomial.C a)) = _
  simp [planeMap]

theorem plane_ext {p r : T →+* W}
    (hc : ∀ a : k, p (algebraMap k T a) = r (algebraMap k T a))
    (hx : p (x k) = r (x k)) (ht : p (t k) = r (t k)) : p = r := by
  refine Polynomial.ringHom_ext ?_ ht
  exact DFunLike.congr_fun (show p.comp Polynomial.C = r.comp Polynomial.C from
    Polynomial.ringHom_ext hc hx)

variable [CharZero k]

theorem upper_coords :
    Infiber.upperPoint k (eC k) = ε ∧ Infiber.upperPoint k (fC k) = 0 ∧
    Infiber.upperPoint k (hC k) = 0 := by
  obtain ⟨a,b,c⟩ := Infiber.upper_reads k
  change _ = 2 * (0 : D) at c
  exact ⟨a,b,by rwa [mul_zero] at c⟩

theorem north_eq :
    (planeMap k).comp (north k).toRingHom =
    (coeff k).comp (Infiber.upperPoint k).toRingHom := by
  obtain ⟨a,b,c⟩ := upper_coords k
  have h := (mul_comm (axisX k) (eta k)).trans (mixed k)
  apply cone_ext
  · intro z
    change planeMap k (north k (algebraMap k S z)) = coeff k (Infiber.upperPoint k _)
    rw [AlgHom.commutes,AlgHom.commutes,plane_c]
  · change planeMap k (north k (eC k)) = coeff k (Infiber.upperPoint k (eC k))
    rw [north_e,a,plane_t]
    rfl
  · change planeMap k (north k (fC k)) = coeff k (Infiber.upperPoint k (fC k))
    rw [north_f,b,map_zero,map_mul,map_neg,map_pow,plane_x,plane_t,neg_mul,sq,
      mul_assoc,h,mul_zero,neg_zero]
  · change planeMap k (north k (hC k)) = coeff k (Infiber.upperPoint k (hC k))
    rw [north_h,c,map_zero,map_mul,map_mul,plane_x,plane_t,mul_assoc,h,mul_zero]

theorem north_forced (f : T →+* W) (g : D →+* W)
    (h : ∀ a : S, f (north k a) = g (Infiber.upperPoint k a)) :
    f (t k) = g ε ∧ g ε * f (x k) = 0 := by
  have ht := h (eC k)
  rw [north_e,(upper_coords k).1] at ht
  have hz := h (hC k)
  rw [north_h,(upper_coords k).2.2,map_zero,map_mul,map_mul,ht,mul_assoc] at hz
  have u := (isUnit_iff_ne_zero.mpr (by norm_num : (-2:k) ≠ 0)).map
    (f.comp (algebraMap k T))
  rw [RingHom.comp_apply,map_neg (algebraMap k T),map_ofNat] at u
  refine ⟨ht,?_⟩
  rw [mul_comm]
  exact u.mul_left_cancel (hz.trans (mul_zero _).symm)

end
end GLCJet.Upper
