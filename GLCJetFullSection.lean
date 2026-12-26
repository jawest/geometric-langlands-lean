import GLCJetFullFiber
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "V" => Localization.Away (t k)
local notation "sp" D:max => Spec (CommRingCat.of D)
local notation "L" => Localization.Away (x k)
local notation "P" => Polynomial k
open IsLocalization
local notation "D" => Localization.Away (Polynomial.X : P)
local notation "j" => algebraMap T L
local notation "i" => algebraMap P D

def retain : D →+* L :=
  Away.lift (Polynomial.X : P) (g := (j).comp Polynomial.C)
    (show IsUnit (j (x k)) from Away.algebraMap_isUnit _)

omit [CharZero k] in
theorem retain_on (p : P) : retain k (i p) = j (Polynomial.C p) := Away.lift_eq _ _ _

omit [CharZero k] in
theorem retain_reciprocal :
    (retain k).comp (reciprocal k) = (change k).comp Polynomial.C := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,reciprocal_C,retain_on]
    exact (change_c k a).symm
  · change retain k (reciprocal k Polynomial.X) = change k (x k)
    have h := congrArg (retain k) (reciprocal_X k)
    rw [map_mul,retain_on,map_one] at h
    rw [change_x]
    exact (show IsUnit (j (x k)) from Away.algebraMap_isUnit _).mul_right_inj.mp (h.trans (xy k).symm)

local instance line_exists : HasPushout (firstEdge k) (secondEdge k) :=
  (zero_pushout k).hasPushout

abbrev line := pushout (firstEdge k) (secondEdge k)
def axis (b : Bool) : sp P ⟶ line k := if b then pushout.inr _ _ else pushout.inl _ _
def forgetFiber : sp T ⟶ sp P := Spec.map (CommRingCat.ofHom (Polynomial.C : P →+* T))

theorem project_compatible : basicIn (x k) ≫ forgetFiber k ≫ axis k false =
    otherEdge k ≫ forgetFiber k ≫ axis k true := by
  have a : basicIn (x k) ≫ forgetFiber k =
      Spec.map (CommRingCat.ofHom (retain k)) ≫ firstEdge k := by
    rw [basicIn,forgetFiber,firstEdge,basicIn,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    have e : (retain k).comp (i) = (j).comp Polynomial.C := RingHom.ext (retain_on k)
    rw [e]
  have b : otherEdge k ≫ forgetFiber k =
      Spec.map (CommRingCat.ofHom (retain k)) ≫ secondEdge k := by
    rw [otherEdge,forgetFiber,secondEdge,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,retain_reciprocal]
  have c : firstEdge k ≫ axis k false = secondEdge k ≫ axis k true := pushout.condition
  rw [← Category.assoc,← Category.assoc,a,b,Category.assoc,Category.assoc,c]

def project : space k ⟶ line k :=
  (glued k).desc _ _ (project_compatible k)

theorem project_chart (b : Bool) : leg k b ≫ project k = forgetFiber k ≫ axis k b := by
  cases b
  · exact (glued k).inl_desc _ _ _
  · exact (glued k).inr_desc _ _ _

def fiberIso : line k ≅ pullback (moment k) (vertexIn k) := (zero_pushout k).isoPushout.symm

def zeroMap : line k ⟶ space k := (fiberIso k).hom ≫ pullback.fst _ _
def toPoint : line k ⟶ sp k := (fiberIso k).hom ≫ pullback.snd _ _

theorem vertex_fiber : IsPullback (zeroMap k) (toPoint k) (moment k) (vertexIn k) :=
  IsPullback.of_iso_pullback ⟨by rw [zeroMap,toPoint,Category.assoc,Category.assoc,
    pullback.condition]⟩ (fiberIso k) rfl rfl

theorem zero_chart (b : Bool) : axis k b ≫ zeroMap k = zeroIn k ≫ leg k b := by
  have h : axis k b ≫ (fiberIso k).hom = zeroLeg k b := by
    cases b
    · exact (zero_pushout k).inl_isoPushout_inv
    · exact (zero_pushout k).inr_isoPushout_inv
  rw [zeroMap,← Category.assoc,h]
  exact lift_fst k _ _ _ (vertex_chart k) b

theorem is_section : zeroMap k ≫ project k = 𝟙 (line k) := by
  have r : zeroIn k ≫ forgetFiber k = 𝟙 (sp P) := by
    rw [zeroIn,forgetFiber,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have e : (erase k).comp Polynomial.C = RingHom.id P := RingHom.ext (erase_C k)
    rw [e]
    exact Spec.map_id _
  have s (b : Bool) : axis k b ≫ zeroMap k ≫ project k = axis k b ≫ 𝟙 _ := by
    rw [← Category.assoc,zero_chart,Category.assoc,project_chart,← Category.assoc,r,
      Category.id_comp,Category.comp_id]
  exact pushout.hom_ext (s false) (s true)

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
