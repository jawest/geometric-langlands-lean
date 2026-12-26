import GLCJetTorGluing

/-! Match the two module sheaf arrows with actual restrictions in Tor. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Equalizer
open GLCSchemeModulePullback
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "A" => LaurentPolynomial k
local notation "B" => model k

variable (c : PairedLine k)

theorem coordinates_n : Function.Bijective (ns k c) := by
  let e := localFrame k Side.zero c.n
  let f := (SheafOfModules.evaluation.{u} (model k).ringCatSheaf (op ⊤)).mapIso e
  let g := (Sections.coordinate k Side.zero).toEquiv
  let h := (ConcreteCategory.bijective_of_isIso f.hom)
  have w (p : P) : g (f.hom (ns k c p)) = p := by
    change Sections.coordinate k Side.zero ((localFrame k Side.zero c.n).hom.val.app
      (op ⊤) (localSection k Side.zero (M := c.northM) (c.n p))) = _
    rw [on_frame,Sections.coordinate_polynomial]
  exact ⟨fun a b hab => (w a).symm.trans ((congrArg (g ∘ f.hom) hab).trans (w b)),
    fun x => ⟨g (f.hom x),h.1 (g.injective (w _))⟩⟩

theorem coordinates_s : Function.Bijective (ss k c) := by
  let e := localFrame k Side.infinity c.s
  let f := (SheafOfModules.evaluation.{u} (model k).ringCatSheaf (op ⊤)).mapIso e
  let g := (Sections.coordinate k Side.infinity).toEquiv
  let h := (ConcreteCategory.bijective_of_isIso f.hom)
  have w (p : P) : g (f.hom (ss k c p)) = p := by
    change Sections.coordinate k Side.infinity ((localFrame k Side.infinity c.s).hom.val.app
      (op ⊤) (localSection k Side.infinity (M := c.southM) (c.s p))) = _
    rw [on_frame,Sections.coordinate_polynomial]
  exact ⟨fun a b hab => (w a).symm.trans ((congrArg (g ∘ f.hom) hab).trans (w b)),
    fun x => ⟨g (f.hom x),h.1 (g.injective (w _))⟩⟩

def joins (p q : P) : Prop :=
    ∃! x : (spanSheaf k c).val.obj (op ⊤),
      (northLeg k c).val.app (op ⊤) x = ns k c p ∧
      (southLeg k c).val.app (op ⊤) x = ss k c q

variable [CharZero k]
attribute [local instance] northAction southAction openAction

def traceNorth (a b : P) : laurentTor k :=
  readOverlap k
    (readSection k ((northBoundary k (signedLine k)).val.app (op ⊤) (ns k (signedLine k) a)))
    (readSection k ((northBoundary k (extraLine k)).val.app (op ⊤) (ns k (extraLine k) b)))

def traceSouth (a b : P) : laurentTor k :=
  readOverlap k
    (readSection k ((southBoundary k (signedLine k)).val.app (op ⊤) (ss k (signedLine k) a)))
    (readSection k ((southBoundary k (extraLine k)).val.app (op ⊤) (ss k (extraLine k) b)))

theorem actual_north (a b : P) :
    traceNorth k a b = northRestrict k (nPair k a b) := by
  rw [traceNorth,north_read,north_read,n_restrict]

theorem actual_south (a b : P) :
    traceSouth k a b = southRestrict k (sPair k a b) := by
  rw [traceSouth,south_read,south_read,s_restrict]

theorem actual_glue (a b p q : P) :
    northRestrict k (nPair k a b) = southRestrict k (sPair k p q) ↔
      joins k (signedLine k) a p ∧ joins k (extraLine k) b q := by
  rw [n_restrict,s_restrict,readOverlap_eq,joins,joins,section_matching,section_matching]

theorem missing_two :
    traceSouth k 0 1 = (2 : Localization.Away (GLCJet.LineSlTwo.Gr.Moment.x k)) • southQuadratic k ∧
    traceSouth k 0 1 ≠ southRestrict k (southExtra k) := by
  rw [actual_south,sPair,map_zero,zero_smul,zero_add,mul_one,south_quad_scale,
    map_ofNat,map_ofNat]
  refine ⟨rfl,?_⟩
  rw [two_smul]
  exact fun h => (quadratic_survives k).1 (add_eq_left.mp h)

end
end GLCJet.Excess

/-! The overlap sections cover exactly the generated plane. -/
namespace GLCJet.Excess
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Equalizer
open GLCSchemeModulePullback
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 512
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "Laur" => LaurentPolynomial k
local notation "B" => model k

open GLCJet.LineSlTwo.Gr.Moment
local notation "L" => Localization.Away (x k)
local notation "W" => Scheme.Opens.toScheme (Overlap.punctured k)

theorem read_bijective : Function.Bijective (readSection k) := by
  let f := (SheafOfModules.evaluation.{u} (W).ringCatSheaf (op ⊤)).mapIso
    (Twist.trivial (Twist.projection k Side.zero))
  exact (Twist.coeff k).bijective.comp (ConcreteCategory.bijective_of_isIso f.hom)

variable [CharZero k]
attribute [local instance] northAction southAction openAction

def northSum (a : (signedLine k).northM) (b : (extraLine k).northM) : affineTor k :=
  (show ↥(northSpan k) from a).val +
    (show singleAxis (A := Polynomial k) (northExtra k) from b).val

def southSum (a : (signedLine k).southM) (b : (extraLine k).southM) : reciprocalTor k :=
  (show ↥(southSpan k) from a).val +
    (show singleAxis (A := Polynomial k) (southExtra k) from b).val

theorem on_north (a b : P) :
    traceNorth k a b =
      northRestrict k (northSum k ((signedLine k).n a) ((extraLine k).n b)) :=
  actual_north k a b

theorem on_south (a b : P) :
    traceSouth k a b =
      southRestrict k (southSum k ((signedLine k).s a) ((extraLine k).s b)) :=
  (actual_south k a b).trans (congrArg (southRestrict k) (s_pair_frame k a b).symm)

abbrev planeTor := ↥(Submodule.span L {northOnOpen k,northQuadratic k})

def reducedAction : Module Laur (planeTor k) := Module.compHom _ (axisIn k)

attribute [local instance] reducedAction

def expand : (Laur × Laur) →ₗ[Laur] planeTor k where
  toFun v := ⟨readOverlap k v.1 v.2,(overlap_span k _).mpr ⟨_,_,rfl⟩⟩
  map_add' p q := by
    apply Subtype.ext
    change readOverlap k (p.1 + q.1) (p.2 + q.2) =
      readOverlap k p.1 p.2 + readOverlap k q.1 q.2
    simp only [readOverlap,northColumns,map_add,add_smul]
    exact add_add_add_comm _ _ _ _
  map_smul' c p := by
    apply Subtype.ext
    change readOverlap k (c*p.1) (c*p.2) = axisIn k c • readOverlap k p.1 p.2
    simp only [readOverlap,northColumns,map_mul,mul_smul,smul_add]

def overlapFrame : (Laur × Laur) ≃ₗ[Laur] planeTor k :=
  LinearEquiv.ofBijective (expand k) (by
    constructor
    · intro p q h
      have e := (readOverlap_eq k p.1 p.2 q.1 q.2).mp (congrArg Subtype.val h)
      exact Prod.ext e.1 e.2
    · rintro ⟨z,hz⟩
      obtain ⟨a,b,h⟩ := (overlap_span k z).mp hz
      exact ⟨(a,b),Subtype.ext h⟩)

abbrev overlapSections := ↑((overlapPush k).val.obj (op ⊤))

def onOverlapSections : (overlapSections k × overlapSections k) ≃ planeTor k :=
  let e := Equiv.ofBijective (readSection k) (read_bijective k)
  (Equiv.prodCongr e e).trans (overlapFrame k).toEquiv

theorem onOverlap_val (p q : overlapSections k) :
    (onOverlapSections k (p,q)).val = readOverlap k (readSection k p) (readSection k q) := rfl

end
end GLCJet.Excess
