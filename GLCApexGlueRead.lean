import GLCApexGlueJoin
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

variable {x : ApexNet.Local d} {a : ApexNet.Plan x (𝟙 (Index K))}
  {q r : ConeData a.apex 0}

theorem read_edge {b y : ConeData d 0} (l : ConeData d 1)
    (s : (under d).δ 1 l = b) (t : (under d).δ 0 l = y)
    (u : b.tip = Right.point X) (v : y.tip = Right.point Y)
    {f : X ⟶ Y} (e : l.tip = edge f) (i : K _⦋0⦌) :
    gen (named b u i ≫ f) = gen (named y v i) := by
  obtain ⟨l₁,l₂,l₃⟩ := sides i s t
  rw [gen_comp]
  exact (gen_triangle _ _ _ (l.cells.app _ i)
    ⟨l₁.trans (named_exists _ u i).choose_spec,l₂.trans e,
      l₃.trans (named_exists _ v i).choose_spec⟩).symm

namespace Joined
variable (z : Joined a q) (w : Joined a r)

theorem target : z.cone.tip = Right.point (tip q) :=
  z.atTip.trans (simplicialNerveVertices.injective rfl)

abbrev path (v : K _⦋0⦌) := named z.cone z.target v

theorem agrees (i : Window K) (v : (i.val : SSet) _⦋0⦌) :
    gen (inside a i v ≫ leg q (node i)) = gen (z.path v.val) := by
  let y := (restrict i.val.ι (d:=d) rfl).app _ z.cone
  have t : y.tip = Right.point (tip q) := z.target
  have p : named y t v = z.path v.val :=
    edge_injective ((named_exists y t v).choose_spec.symm.trans
      (named_exists _ z.target v.val).choose_spec)
  exact (read_edge (z.step i) (z.start i) (z.finish i) (name a i) t
    ((z.over i).trans (leg_exists q _).choose_spec) v).trans (congrArg gen p)

/-- Actual local triangles share the restricted global comparison.
Their tips are fillers of the supplied edges. -/
theorem tile {i j : Window K} (e : i ≤ j) :
    ∃ t : ApexNet.U d i _⦋2⦌, (ApexNet.U d i).δ 2 t = ApexNet.edge a e ∧
      (ApexNet.U d i).δ 1 t = z.step i ∧
      (ApexNet.U d i).δ 0 t = (ApexNet.cut d e).app _ (z.step j) := by
  apply Assembly.Frame.triangle
  · have p := (ApexNet.ends a e).1
    unfold Assembly.src
    rw [p]
    exact Assembly.anchored_of_initial (x.initial i)
  · exact (z.start i).trans (ApexNet.ends a e).1.symm
  · exact (z.finish i).trans ((congrArg ((ApexNet.cut d e).app _) (z.finish j)).symm.trans
      (FunctorToTypes.naturality _ _ (ApexNet.cut d e) (SimplexCategory.δ (0 : Fin 2)).op _))
  exact (ApexNet.ends a e).2.trans ((congrArg ((ApexNet.cut d e).app _) (z.start j)).symm.trans
    (FunctorToTypes.naturality _ _ (ApexNet.cut d e) (SimplexCategory.δ (1 : Fin 2)).op _))

/-- A map respecting the global legs in the homotopy category
also respects every apex leg, by local initiality. -/
theorem reflects {g : tip q ⟶ tip r}
    (e : ∀ v, gen (z.path v ≫ g) = gen (w.path v)) (i : Window K) :
    gen (leg q (node i) ≫ g) = gen (leg r (node i)) := by
  apply stage_detect a i
  intro v
  rw [← assoc,gen_comp (_ ≫ _),z.agrees,← gen_comp,e,w.agrees]

end Joined

end GLCFoundations.ApexGlue
