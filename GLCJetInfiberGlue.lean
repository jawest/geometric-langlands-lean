import GLCJetInfiberAffine
import GLCJetFullSection

/-! The pullback is the projective line glued from the reciprocal charts over the closed point. -/
namespace GLCJet.Infiber
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "sp" A:max => Spec (CommRingCat.of A)

attribute [local instance] line_exists

abbrev lifted := liftLeg k (testMap k) (zeroIn k) (base k) (chart_pullback k)

omit [CharZero k] in
/-- The overlap still has coordinates X and X⁻¹, over the same closed point. -/
theorem overlap_base :
    firstEdge k ≫ base k false = secondEdge k ≫ base k true := by
  have e : firstEdge k ≫ basePoint k false = secondEdge k ≫ basePoint k true := by
    rw [firstEdge,Puncture.basicIn,basePoint,basePoint,secondEdge,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    let i := algebraMap P (Localization.Away (Polynomial.X : P))
    have h : (reciprocal k).comp (algebraMap k P) = i.comp (algebraMap k P) :=
      RingHom.ext (reciprocal_C k)
    rw [h]
  rw [base,base,← Category.assoc,← Category.assoc,e]

theorem glued_pullback :
    IsPushout (firstEdge k) (secondEdge k) (lifted k false) (lifted k true) := by
  refine fiber_glue k _ _ _ _ _ _ ?_ (zero_compatible k) (overlap_base k)
  intro p
  rw [firstEdge,Puncture.basic_range,Puncture.basic_range]
  change Polynomial.X ∉ p.asIdeal ↔ erase k (Polynomial.C Polynomial.X) ∉ p.asIdeal
  rw [erase_C]

def lineIso : line k ≅ pullback (moment k) (testMap k) :=
  (glued_pullback k).isoPushout.symm

theorem axis_lifted (b : Bool) : axis k b ≫ (lineIso k).hom = lifted k b := by
  cases b
  · exact (glued_pullback k).inl_isoPushout_inv
  · exact (glued_pullback k).inr_isoPushout_inv

theorem line_fst :
    (lineIso k).hom ≫ pullback.fst _ _ = zeroMap k := by
  have h (b : Bool) : axis k b ≫ (lineIso k).hom ≫ pullback.fst _ _ =
      axis k b ≫ zeroMap k := by
    rw [← Category.assoc,axis_lifted,zero_chart]
    exact lift_fst k _ _ _ (chart_pullback k) b
  exact pushout.hom_ext (h false) (h true)

theorem line_snd :
    (lineIso k).hom ≫ pullback.snd _ _ = toPoint k ≫ closed k := by
  have h (b : Bool) : axis k b ≫ (lineIso k).hom ≫ pullback.snd _ _ =
      axis k b ≫ toPoint k ≫ closed k := by
    have hz : axis k b ≫ (fiberIso k).hom = zeroLeg k b := by
      cases b
      · exact (zero_pushout k).inl_isoPushout_inv
      · exact (zero_pushout k).inr_isoPushout_inv
    rw [← Category.assoc,axis_lifted,toPoint,← Category.assoc,← Category.assoc,hz]
    rw [show zeroLeg k b ≫ pullback.snd _ _ = basePoint k b from
      lift_snd k _ _ _ (vertex_chart k) b]
    exact lift_snd k _ _ _ (chart_pullback k) b
  exact pushout.hom_ext (h false) (h true)

theorem line_fiber : IsPullback (zeroMap k) (toPoint k ≫ closed k)
    (moment k) (testMap k) :=
  IsPullback.of_iso_pullback ⟨by
    rw [← line_fst,← line_snd,Category.assoc,Category.assoc,pullback.condition]⟩
    (lineIso k) (line_fst k) (line_snd k)

/-- Every lift factors over the residue field on the base. -/
theorem factor_closed {Y : Scheme.{u}} (f : Y ⟶ space k) (g : Y ⟶ sp D)
    (h : f ≫ moment k = g ≫ testMap k) :
    ∃ p : Y ⟶ sp k, p ≫ closed k = g := by
  let a := (line_fiber k).lift f g h
  exact ⟨a ≫ toPoint k,by
    rw [Category.assoc]
    exact (line_fiber k).lift_snd f g h⟩

/-- A test over any nonzero flat algebra in the scheme universe, using
the global pullback instead of assuming a factorization through one chart. -/
theorem no_flat_lift (B : Type u) [CommRing B] [Algebra D B] [Module.Flat D B]
    [Nontrivial B] (f : sp B ⟶ space k) :
    f ≫ moment k ≠ Spec.map (CommRingCat.ofHom (algebraMap D B)) ≫ testMap k := by
  intro h
  obtain ⟨p,hp⟩ := factor_closed k f _ h
  obtain ⟨r,rfl⟩ := Spec.map_surjective p
  rw [closed,← Spec.map_comp] at hp
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hp)) ε
  change r.hom (Incidence.reduce k ε) = algebraMap D B ε at he
  rw [show Incidence.reduce k ε = 0 from rfl,map_zero] at he
  exact flat_ne B he.symm

theorem no_section (s : sp D ⟶ pullback (moment k) (testMap k)) :
    s ≫ pullback.snd _ _ ≠ 𝟙 _ := by
  intro hs
  apply no_flat_lift k D (s ≫ pullback.fst _ _)
  have hi : Spec.map (CommRingCat.ofHom (algebraMap D D)) = 𝟙 (sp D) :=
    Spec.map_id _
  rw [Category.assoc,pullback.condition,← Category.assoc,hs,hi]

def upperPoint : S →ₐ[k] D := (firstChart k).comp (north k)

theorem upper_reads : reads k (upper ε) (upperPoint k) := chart_upper k

def upperMap : sp D ⟶ sp S := Spec.map (CommRingCat.ofHom (upperPoint k).toRingHom)
def upperLift : sp D ⟶ space k :=
  Spec.map (CommRingCat.ofHom (firstChart k).toRingHom) ≫ leg k false

theorem upper_lift : upperLift k ≫ moment k = upperMap k := by
  rw [upperLift,Category.assoc,on_chart,localMap,← Spec.map_comp]
  rfl

def sectionMap : sp D ⟶ pullback (moment k) (upperMap k) :=
  pullback.lift (upperLift k) (𝟙 _) (by rw [upper_lift,Category.id_comp])

theorem upper_section :
    sectionMap k ≫ pullback.fst _ _ = upperLift k ∧
    sectionMap k ≫ pullback.snd _ _ = 𝟙 _ :=
  ⟨pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩

end
end GLCJet.Infiber
