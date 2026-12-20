import GLCApexCutCharts
import GLCChartColimitTriangle

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ApexCut
open scoped Classical FieldStages.Weights
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights (ambient)
open Cylinder (Witness)
variable {J : Type u} {S T : SSet.{u+1}} {d : shape (Finset J) ⟶ S}

open EndpointPath (I)
open PathExtension (endpoint)
open CoherentNerve.Span (clock)

abbrev root (J : Type u) : Finset J := ∅
abbrev start (i : Finset J) : root J ⟶ i := homOfLE (Finset.empty_subset i)

/-- The prism from the constant least vertex to the identity, including repeated flags. -/
def sweep (J : Type u) : shape (Finset J) ⊗ I ⟶ shape (Finset J) where
  app t z := ULift.up {
    obj i := if z.2.down.toOrderHom i = 0 then ∅ else z.1.down.obj i
    map {i j} l := homOfLE (by
      have h := z.2.down.toOrderHom.monotone (leOfHom l)
      split
      · exact Finset.empty_subset _
      · rename_i a
        rw [if_neg (show z.2.down.toOrderHom j ≠ 0 from
          fun e => a (le_antisymm (h.trans e.le) (Fin.zero_le _)))]
        exact leOfHom (z.1.down.map l)) }
  naturality _ _ _ := rfl

theorem endpoints (J : Type u) :
    endpoint _ 0 ≫ sweep J = Assembly.constant _ (vertex (root J)) ∧
    endpoint _ 1 ≫ sweep J = 𝟙 _ := by
  constructor <;> apply NatTrans.ext <;> funext t z <;> apply ULift.ext <;>
    exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => Subsingleton.elim _ _)

abbrev spoke (i : Finset J) :=
  (sweep J).app (op ⦋1⦌) ((shape (Finset J)).σ 0 (vertex i),ULift.up (𝟙 ⦋1⦌))

theorem spoke_eq (i : Finset J) : spoke i = interval (start i) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

def Reversible (g : shape (Finset J) ⟶ S) := ∀ i, Witness S (g.app _ (spoke i))

/-- The mixed triangle of a chosen cone transports the single marked leg. -/
theorem legs [SSet.Quasicategory S] (x : ConeData d 0) (h : Reversible d)
    (r : Witness S (x.cells.app _ (vertex (root J)))) (i : Finset J) :
    Witness S (x.cells.app _ (vertex i)) := by
  let u := interval (start i)
  let w := x.cells.app (op ⦋1⦌) u
  have t : S.δ 2 w = d.app _ (spoke i) := by
    rw [spoke_eq]
    change S.map (SimplexCategory.δ (2 : Fin 3)).op _ = _
    rw [show SimplexCategory.δ (2 : Fin 3) = front 1 0 by ext a : 3;fin_cases a <;> rfl]
    exact congrFun (NatTrans.congr_app x.base _) u
  have e (a : Fin 2) : S.δ a.castSucc w = x.cells.app _ ((shape (Finset J)).δ a u) := by
    change S.map (SimplexCategory.δ a.castSucc).op _ = _
    rw [show SimplexCategory.δ a.castSucc = both (SimplexCategory.δ a) (𝟙 ⦋0⦌) by
      ext b : 3;fin_cases a <;> fin_cases b <;> rfl]
    exact (congrFun (x.cells.naturality (SimplexCategory.δ a).op) u).symm
  have a : (shape (Finset J)).δ 0 u = vertex i := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have b : (shape (Finset J)).δ 1 u = vertex (root J) := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  rw [← a,← e]
  apply (ChartColimit.pre w (by rw [t];exact h i)).mpr
  exact (show S.δ 1 w = x.cells.app _ (vertex (root J)) from
    (e 1).trans (congrArg (x.cells.app _) b)).symm ▸ r

variable (s : Finset J) (g : shape (Finset J) ⟶ S)

theorem tail_spoke (a : Finset (Outside s)) :
    (tail s g).app _ (spoke a) =
      g.app _ (interval (homOfLE (contains s a))) := by
  rw [spoke_eq]
  exact congrArg (g.app _) (ULift.ext _ _ (ComposableArrows.ext₁
    (show add s ∅ = s by simp [add]) rfl (Subsingleton.elim _ _)))

theorem reversible_iff : Reversible (tail s g) ↔
    ∀ a (l : s ≤ a), Witness S (g.app _ (interval (homOfLE l))) := by
  constructor
  · intro h a l
    obtain ⟨b,rfl⟩ := (image s a).mpr l
    rw [← tail_spoke]
    exact h b
  intro h a
  rw [tail_spoke]
  exact h _ _

/-- No field assumption for this implication. Only the root leg of the
given cocone and the spokes beyond the cut have to be marked. -/
theorem marked [SSet.Quasicategory S] (x : ConeData g 0) (h : Reversible (tail s g))
    (r : Witness S (x.cells.app _ (vertex s))) [SSet.Quasicategory T] (p : S ⟶ T) :
    IsColimitVertex _ (Spaces.applyCone p x) := by
  apply (mapped_iff s g p x).mpr
  apply absolute _ (legs _ h _)
  change Witness S (x.cells.app _ ((inclusion s).app _ (vertex _)))
  rw [show (inclusion s).app _ (vertex (root (Outside s))) = vertex s from
    ULift.ext _ _ (ComposableArrows.ext₀ (by change add s ∅ = s;simp [add]))]
  exact r

end GLCFoundations.ApexCut
