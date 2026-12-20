import GLCApexGlueTrack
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

variable {x : ApexNet.Local d} (a : ApexNet.Plan x (𝟙 (Index K)))
  {i j : Window K} (b : ConeData d 0)

theorem into_window (i : Window K) :
    ∃ f : stage a i ⟶ tip b, ∀ v, gen (inside a i v ≫ f) = gen (leg b v.val) := by
  letI := window_small i
  have r : Compatible (d:=i.val.ι ≫ d)
      (fun v => leg b v.val) := by
    intro v w y l t f e
    exact compatible b _ _ y.val (congrArg Subtype.val l) (congrArg Subtype.val t) f e
  exact named_factor (of_finite i.property.2.2) (x.initial i) (name a i) r

abbrev out (i : Window K) := (into_window a b i).choose

theorem out_eq (i : Window K) (v : (i.val : SSet) _⦋0⦌) :
    gen (inside a i v ≫ out a b i) = gen (leg b v.val) :=
  (into_window a b i).choose_spec v

theorem out_natural (e : i ≤ j) :
    gen (transition a e ≫ out a b j) = gen (out a b i) := by
  apply stage_detect a i
  intro v
  rw [← assoc,gen_comp (_ ≫ _),commute,← gen_comp,out_eq,out_eq]

abbrev byNode (z : Index K _⦋0⦌) : objAt a.apex z ⟶ tip b :=
  eqToHom (congrArg (objAt a.apex) (show z = node (z.obj 0) from ComposableArrows.ext₀ rfl)) ≫
    out a b (z.obj 0)

theorem read_node (i : Window K) : byNode a b (node i) = out a b i := by
  change (𝟙 _) ≫ out a b i = _
  rw [id_comp]

theorem out_compatible : Compatible (byNode a b) := by
  intro u v y l r f e
  obtain ⟨i,j,g,rfl⟩ := ComposableArrows.mk₁_surjective y
  let h : i ≤ j := leOfHom g
  have s : u = node i := l.symm.trans (source h)
  have t : v = node j := r.symm.trans (dest h)
  clear l r
  subst u v
  have p : f = transition a h := edge_injective (e.symm.trans (transition_exists a h).choose_spec)
  rw [p,read_node,read_node]
  exact out_natural a b h

variable [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)
  [Small.{u} (Rungs.Cell K)]

include h in
theorem inverse {q : ConeData a.apex 0} (hq : IsColimitVertex a.apex q) :
    ∃ g : tip q ⟶ tip b, ∀ i, gen (leg q (node i) ≫ g) = gen (out a b i) := by
  letI := small_cells (small_index (K:=K))
  have c : Caps (Index K) := fun _ => cap_index h (Rungs.finite_hull _)
  obtain ⟨g,r⟩ := factor c hq (out_compatible a b)
  exact ⟨g,fun i => (r (node i)).trans (congrArg gen (read_node a b i))⟩

end GLCFoundations.ApexGlue
