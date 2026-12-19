import GLCWideGlue
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Wide
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Windows (Bounds part increasing flat)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {X Y A B T : Ch k}
  {i j l : J} {K : SSet.{u+1}} {g : shape J ⟶ ambient k}

open FieldStages.Weights.Telescope.Idem.Transfer (single)

theorem named (a : (shape J) _⦋1⦌)
    (s : (shape J).map (Right.initial 0).op a = vertex i)
    (t : (shape J).map (Right.tip 0).op a = vertex j) :
    ∃ f : i ⟶ j, a = interval f := by
  obtain ⟨x,y,f,e⟩ := ComposableArrows.mk₁_surjective a.down
  have r : a = interval f := ULift.ext _ _ e
  rw [r] at s t
  have p : x = i := congrArg (fun u => u.down.obj 0) s
  have q : y = j := congrArg (fun u => u.down.obj 0) t
  subst i j
  exact ⟨f,r⟩

def Compatible (b : ∀ i, stage g i ⟶ T) :=
  ∀ ⦃i j⦄ (f : i ⟶ j), gen (along g f ≫ b j) = gen (b i)

variable [IsFiltered J] {b : ∀ i, stage g i ⟶ T}

theorem partialCone (hb : Compatible b) (r : Bounds J) :
    ∃ z : ConeData ((part r).ι ≫ g) 0, z.tip = Right.point T ∧
      ∀ i (p : vertex i ∈ (part r).obj _), ∃ u : stage g i ⟶ T,
        z.cells.app _ ⟨vertex i,p⟩ = edge u ∧ gen u = gen (b i) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  let c : EndCap (part r).ι := (window_cap r.1 r.2).some
  let j := c.top.down.obj 0
  have e : c.top = vertex j := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have l : (ambient k).δ 1 (edge (b j)) = (c.baseCone g).tip :=
    (show (ambient k).δ 1 (edge (b j)) = g.app _ (vertex j) from
      simplicialNerveVertices.injective rfl).trans (congrArg (g.app _) e.symm)
  obtain ⟨a,s,t⟩ := Assembly.lift_edge (Assembly.target_lifts _) (c.baseCone g) (edge (b j)) l
  let z := (under _).δ 0 a
  have ht : z.tip = Right.point T :=
    (congrArg ((ambient k).δ 0) t).trans (simplicialNerveVertices.injective rfl)
  refine ⟨z,ht,?_⟩
  intro i p
  let v : (part r : SSet) _⦋0⦌ := ⟨vertex i,p⟩
  obtain ⟨f,hf⟩ := named (i := i) (j := j) (c.add v) (c.head v) ((c.tail v).trans e)
  have he : (c.baseCone g).cells.app _ v = edge (along g f) := by
    change (ambient k).map (single 0).op (g.app _ (c.add v)) = _
    rw [hf,show single 0 = 𝟙 ⦋1⦌ from by ext m : 3;fin_cases m <;> rfl,
      op_id,FunctorToTypes.map_id_apply]
    exact (arrow_exists g f).choose_spec
  obtain ⟨u,q⟩ := chain_of_edge (X := stage g i) (Y := T) (z.cells.app _ v)
    ((namedLeg v z).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg v z).tgt_eq.trans ht)
  obtain ⟨w,d,o⟩ := sides v s (show (under _).δ 0 a = z from rfl)
  refine ⟨u,q,?_⟩
  have h := gen_triangle (along g f) (b j) u (a.cells.app _ v)
    ⟨w.trans he,d.trans t,o.trans q⟩
  rw [← gen_comp] at h
  exact h.trans (hb f)

theorem realize (ht : flat T) (hb : Compatible b) :
    ∃ z : ConeData g 0, z.tip = Right.point T ∧
      ∀ i, ∃ u : stage g i ⟶ T, z.cells.app _ (vertex i) = edge u ∧ gen u = gen (b i) := by
  choose z t h using partialCone hb
  let c : Family g T := ⟨z,t⟩
  refine ⟨c.glue ht,rfl,fun i => average ht (c.batch (vertex i)) (b i) ?_⟩
  exact fun r => h _ i (Family.pick (vertex i) r).property

theorem factor {x : ConeData g 0} (hx : IsColimitVertex g x)
    (ht : flat T) (hb : Compatible b) :
    ∃ f : tip x ⟶ T, ∀ i, gen (inc x i ≫ f) = gen (b i) := by
  obtain ⟨z,hz,h⟩ := realize ht hb
  obtain ⟨a,s,t⟩ := Square.initial_edge hx z
  obtain ⟨f,e⟩ := chain_of_edge (X := tip x) (Y := T) a.tip
    ((congrArg ConeData.tip s).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip t).trans hz)
  refine ⟨f,fun i => ?_⟩
  obtain ⟨u,l,m⟩ := readPost (vertex i) s t e
  obtain ⟨v,r,n⟩ := h i
  exact m.symm.trans ((congrArg gen (edge_injective (l.symm.trans r))).trans n)

end GLCFoundations.FilteredField.Wide
