import GLCProbeSupport
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
open Windows (Bounds part)
open Spaces (applyCone)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {A : Ch k}
  {i j : J} {g : shape J ⟶ ambient k} {w : ConeData g 0}
open Wide (loops send tip inc action respects leg_exists)
open FieldStages.Weights.Telescope.Compact (push push_comp)
open Moore (edgeClass)
variable {r : Bounds J} {q : ConeData (piece g r) 0} {a : ConeData (piece g r) 1}

abbrev leg (q : ConeData (piece g r) 0) (i : J)
    (h : vertex i ∈ (part r).obj (op ⦋0⦌)) : Wide.stage g i ⟶ tip q :=
  (leg_exists q ⟨vertex i,h⟩).choose

/-- The restriction includes the mixed triangle of this arrow.
Both vertex labels are fixed, even for parallel arrows. -/
theorem triangle (q : ConeData (piece g r) 0) (f : i ⟶ j)
    (h : interval f ∈ (part r).obj (op ⦋1⦌))
    (u : vertex i ∈ (part r).obj (op ⦋0⦌)) (v : vertex j ∈ (part r).obj (op ⦋0⦌)) :
    Nonempty (Homotopy (leg q i u) (Wide.along g f ≫ leg q j v)) := by
  let z : (part r : SSet) _⦋1⦌ := ⟨interval f,h⟩
  let b := q.cells.app (op ⦋1⦌) z
  have t : (ambient k).δ 2 b = edge (Wide.along g f) := by
    change (ambient k).map (SimplexCategory.δ (2 : Fin 3)).op _ = _
    rw [show SimplexCategory.δ (2 : Fin 3) = front 1 0 by ext a : 3; fin_cases a <;> rfl]
    exact (congrFun (NatTrans.congr_app q.base _) z).trans (Wide.arrow_exists g f).choose_spec
  have p (a : Fin 2) : (ambient k).δ a.castSucc b = q.cells.app _ ((part r : SSet).δ a z) := by
    change (ambient k).map (SimplexCategory.δ a.castSucc).op _ = _
    rw [show SimplexCategory.δ a.castSucc = both (SimplexCategory.δ a) (𝟙 ⦋0⦌) by
      ext c : 3; fin_cases a <;> fin_cases c <;> rfl]
    exact (congrFun (q.cells.naturality (SimplexCategory.δ a).op) z).symm
  have l : (part r : SSet).δ 0 z = ⟨vertex j,v⟩ :=
    Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have m : (part r : SSet).δ 1 z = ⟨vertex i,u⟩ :=
    Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  apply (mappingGen_eq_iff k _ _).mp
  rw [gen_comp]
  exact gen_triangle _ _ _ b ⟨t,
    (p 0).trans ((congrArg (q.cells.app _) l).trans (leg_exists q _).choose_spec),
    (p 1).trans ((congrArg (q.cells.app _) m).trans (leg_exists q _).choose_spec)⟩

variable [IsFiltered J]

/-- Eventual equality holds inside any cocone on a large enough window,
for the two original loop representatives. No strictification of q. -/
theorem equalize (hw : IsColimitVertex g w) (good : PerfectNerve.Good A)
    (x : loops A (Wide.stage g i)) (y : loops A (Wide.stage g j))
    (eq : Based (send A (inc w i) x) (send A (inc w j) y)) :
    ∃ s : Bounds J, ∀ b ≥ s,
      ∃ (u : vertex i ∈ (part b).obj (op ⦋0⦌)) (v : vertex j ∈ (part b).obj (op ⦋0⦌)),
      ∀ q : ConeData (piece g b) 0, Based (send A (leg q i u) x) (send A (leg q j v) y) := by
  obtain ⟨l,f,p,h⟩ := (Wide.meet_loop hw good x y).mp eq
  obtain ⟨r₁,t₁⟩ := Windows.exhaust (op ⦋1⦌) (interval f)
  obtain ⟨r₂,t₂⟩ := Windows.exhaust (op ⦋1⦌) (interval p)
  refine ⟨r₁ ⊔ r₂,?_⟩
  intro b hb
  have hf := Windows.increasing (le_sup_left.trans hb) _ t₁
  have hp := Windows.increasing (le_sup_right.trans hb) _ t₂
  have at_src {a : J} (e : a ⟶ l) (he : interval e ∈ (part b).obj (op ⦋1⦌)) :
      vertex a ∈ (part b).obj (op ⦋0⦌) := by
    rw [show vertex a = (shape J).δ 1 (interval e) from ULift.ext _ _ (ComposableArrows.ext₀ rfl)]
    exact (part b).map _ he
  have at_end : vertex l ∈ (part b).obj (op ⦋0⦌) := by
    rw [show vertex l = (shape J).δ 0 (interval f) from ULift.ext _ _ (ComposableArrows.ext₀ rfl)]
    exact (part b).map _ hf
  refine ⟨at_src f hf,at_src p hp,?_⟩
  intro q
  rw [Wide.square,action,action] at h ⊢
  rw [respects 1 A (triangle q f hf (at_src f hf) at_end).some,
      respects 1 A (triangle q p hp (at_src p hp) at_end).some,← push_comp,← push_comp]
  exact congrArg (fun z => (push 1 A (leg q l at_end)).hom z) h

end GLCFoundations.FilteredField.Probe
