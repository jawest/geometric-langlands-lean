import GLCJetClosedRange

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
set_option synthInstance.maxHeartbeats 120000
local notation "sp" A:max => Spec (CommRingCat.of A)
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)
local notation "P₀" => Polynomial k
local notation "B" => Polynomial S

/-- The literal scheme fiber product over Spec k. -/
abbrev target := pullback (coneBase k) (Standard.structureMap k)

omit [CharZero k] in
theorem chart_eq :
    drop k ≫ coneBase k = (baseChange k ≫ projLeg k b) ≫ Standard.structureMap k := by
  rw [Category.assoc,projLeg,Standard.inclusion_base]
  exact (chart_product k).w

def ambient : sp B ⟶ target k :=
  pullback.lift (drop k) (baseChange k ≫ projLeg k b) (chart_eq k b)

omit [CharZero k] in
theorem ambient_fst : ambient k b ≫ pullback.fst _ _ = drop k := pullback.lift_fst _ _ _

omit [CharZero k] in
theorem ambient_snd : ambient k b ≫ pullback.snd _ _ = baseChange k ≫ projLeg k b :=
  pullback.lift_snd _ _ _

omit [CharZero k] in
theorem ambient_square : IsPullback (ambient k b) (baseChange k)
    (pullback.snd (coneBase k) (Standard.structureMap k)) (projLeg k b) := by
  have outer : IsPullback (ambient k b ≫ pullback.fst _ _) (baseChange k)
      (coneBase k) (projLeg k b ≫ Standard.structureMap k) := by
    rw [ambient_fst,projLeg,Standard.inclusion_base]; exact chart_product k
  exact IsPullback.of_right outer (ambient_snd k b)
    (IsPullback.of_hasPullback (coneBase k) (Standard.structureMap k))

instance ambient_open : IsOpenImmersion (ambient k b) := (open_base (ambient_square k b)).1

omit [CharZero k] in
theorem target_cover (z : target k) : ∃ i, z ∈ Set.range (ambient k i).base := by
  let y := (pullback.snd (coneBase k) (Standard.structureMap k)).base z
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show y ∈ ⨆ j, Standard.patch k j from by rw [Standard.covers]; exact Set.mem_univ y)
  rw [← Standard.image k j] at hj
  fin_cases j
  · exact ⟨false,((open_base (ambient_square k false)).2 z).mpr hj⟩
  · exact ⟨true,((open_base (ambient_square k true)).2 z).mpr hj⟩

theorem over_field : moment k ≫ coneBase k = toLine k ≫ Standard.structureMap k := by
  have e (a : Bool) : insertChart k a ≫ moment k ≫ coneBase k =
      insertChart k a ≫ toLine k ≫ Standard.structureMap k := by
    rw [← Category.assoc,← Category.assoc,map_cone,← cut_cone,toLine,map_line,
      ← cut_slope,Category.assoc,Category.assoc,Category.assoc,chart_eq,Category.assoc]
  exact (assembly k).hom_ext (e false) (e true)

def pairMap : space k ⟶ target k :=
  pullback.lift (moment k) (toLine k) (over_field k)

theorem pair_fst : pairMap k ≫ pullback.fst _ _ = moment k := pullback.lift_fst _ _ _
theorem pair_snd : pairMap k ≫ pullback.snd _ _ = toLine k := pullback.lift_snd _ _ _

theorem on_ambient : insertChart k b ≫ pairMap k = cut k b ≫ ambient k b := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,pair_fst,ambient_fst,cut_cone,map_cone]
  · rw [Category.assoc,Category.assoc,pair_snd,ambient_snd,← Category.assoc (cut k b),
      cut_slope,toLine,map_line]

/-- The scheme inverse image on each product chart is the incidence quotient map. -/
theorem cut_square : IsPullback (insertChart k b) (cut k b) (pairMap k) (ambient k b) := by
  have h : IsPullback (insertChart k b) (cut k b ≫ baseChange k)
      (pairMap k ≫ pullback.snd _ _) (projLeg k b) := by
    rw [pair_snd]; exact line_square k b
  exact IsPullback.of_bot h (on_ambient k b) (ambient_square k b)

theorem pair_closed : IsClosedImmersion (pairMap k) := by
  refine IsLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (pairCover (ambient k) (target_cover k)) ?_
  intro i
  change IsClosedImmersion (pullback.snd (pairMap k) (ambient k i.down))
  rw [← (cut_square k i.down).isoPullback_inv_snd]
  haveI := cut_closed k i.down
  infer_instance

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
