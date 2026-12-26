import GLCJetSkyLinear

namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
open GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 120000
variable [CharZero k]
local notation "F" => ambient k
local notation "B" => Standard.ProjLine k

def keep : P →+* Q :=
  Polynomial.eval₂RingHom ((coeff k).comp (algebraMap k D)) (axisX k)

omit [CharZero k] in
theorem red_keep : (red k).comp (keep k) = RingHom.id P := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,keep,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      red_coeff,Infiber.reduce_scalar,RingHom.id_apply]
  · simp only [RingHom.comp_apply,keep,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      red_X,RingHom.id_apply]

omit [CharZero k] in
theorem origin_keep : (origin k).comp (keep k) = Polynomial.evalRingHom 0 := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [origin,keep,atZero_coeff,Infiber.reduce_scalar]
  · rw [RingHom.comp_apply,show keep k Polynomial.X = axisX k from Polynomial.eval₂_X _ _,
      origin_X]
    simp

def dropX : sp Q ⟶ sp P := Spec.map (CommRingCat.ofHom (keep k))

omit [CharZero k] in
theorem flat_part : thin k ≫ dropX k = 𝟙 _ := by
  rw [thin,dropX,← Spec.map_comp,← CommRingCat.ofHom_comp,red_keep]
  exact Spec.map_id _

omit [CharZero k] in
theorem along :
    (firstEdge k ≫ thin k) ≫ dropX k ≫ projLeg k false = secondEdge k ≫ projLeg k true := by
  rw [Category.assoc,← Category.assoc (thin k),flat_part,Category.id_comp]
  exact (proj_pushout k).w

def forgetJet : F ⟶ B := (upper_fiber k).desc _ _ (along k)
theorem forget_north : nx k ≫ forgetJet k = dropX k ≫ projLeg k false :=
  (upper_fiber k).inl_desc _ _ _
theorem forget_south : sy k ≫ forgetJet k = projLeg k true :=
  (upper_fiber k).inr_desc _ _ _

def reduced : B ⟶ F :=
  (proj_pushout k).desc (thin k ≫ nx k) (sy k) (by rw [← Category.assoc,patch_agree])
theorem reduced_north : projLeg k false ≫ reduced k = thin k ≫ nx k :=
  (proj_pushout k).inl_desc _ _ _
theorem reduced_south : projLeg k true ≫ reduced k = sy k :=
  (proj_pushout k).inr_desc _ _ _
theorem retraction : reduced k ≫ forgetJet k = 𝟙 _ := by
  apply (proj_pushout k).hom_ext
  · rw [← Category.assoc,reduced_north,Category.assoc,forget_north,← Category.assoc,flat_part,
      Category.id_comp,Category.comp_id]
  · rw [← Category.assoc,reduced_south,forget_south,Category.comp_id]

def marked : (B : Scheme.{u}) := (forgetJet k).base (vertex k)

omit [CharZero k] in
theorem affine_vertex : ((dropX k).base (mark k) : PrimeSpectrum P).asIdeal =
    RingHom.ker (Polynomial.evalRingHom (0 : k)) := by
  rw [← origin_keep]; rfl

theorem vertex_proj :
    marked k = (Standard.inclusion k 0).base ((dropX k).base (mark k)) := by
  change (nx k ≫ forgetJet k).base (mark k) = _
  rw [forget_north]
  rfl

theorem north_mem : marked k ∈ Standard.patch k 0 := by
  rw [vertex_proj,← Standard.image]
  exact ⟨_,rfl⟩

theorem south_miss : marked k ∉ Standard.patch k 1 := by
  haveI := Standard.inclusion_open k 1
  rw [vertex_proj,← Standard.image]
  change (Standard.inclusion k 0).base _ ∉ Set.range (Standard.inclusion k 1).base
  rw [← (open_base (proj_square k)).2,firstEdge,Puncture.basic_range]
  change ¬ Polynomial.X ∉ ((dropX k).base (mark k) : PrimeSpectrum P).asIdeal
  rw [affine_vertex,RingHom.mem_ker]
  simp

theorem marked_lifts : (reduced k).base (marked k) = vertex k := by
  rw [vertex_proj]
  change (projLeg k false ≫ reduced k).base ((dropX k).base (mark k)) = _
  rw [reduced_north]
  apply congrArg (nx k).base
  apply PrimeSpectrum.ext
  change ((dropX k ≫ thin k).base (mark k) : PrimeSpectrum Q).asIdeal = _
  rw [dropX,thin,← Spec.map_comp,← CommRingCat.ofHom_comp]
  change RingHom.ker ((origin k).comp ((keep k).comp (red k))) = RingHom.ker (origin k)
  have e : (origin k).comp ((keep k).comp (red k)) = origin k := by
    apply patch_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,red_coeff]
      change ((origin k).comp (keep k)) _ = _
      rw [origin_keep,Polynomial.coe_evalRingHom,Polynomial.eval_C]
      rw [origin,RingHom.comp_apply,atZero_coeff]
    · rw [RingHom.comp_apply,RingHom.comp_apply,red_X]
      exact congrArg (origin k) (Polynomial.eval₂_X _ _)
  rw [e]

end
end GLCJet.Sky
