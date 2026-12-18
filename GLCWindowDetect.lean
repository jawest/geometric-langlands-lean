import GLCWindowLeg
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

abbrev Bounds (J : Type u) [SmallCategory J] := Finset J × Finset (Ar J)
abbrev part (r : Bounds J) := window r.1 r.2

theorem increasing : Monotone (part (J := J)) := by
  intro i j h t x a
  exact ⟨fun u => h.1 (a.1 u),fun u v f => h.2 (a.2 u v f)⟩

/-- Include all composite arrows of a flag, not just its vertices. -/
theorem exhaust (t : SimplexCategoryᵒᵖ) (x : (shape J).obj t) :
    ∃ r : Bounds J, x ∈ (part r).obj t := by
  let L := Idx t.unop.len
  let a : Ar L → Ar J := fun e => label (x.down.map e.2.2)
  refine ⟨⟨(Set.finite_range x.down.obj).toFinset,(Set.finite_range a).toFinset⟩,?_,?_⟩
  · exact fun i => (Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩
  exact fun i j f => (Set.Finite.mem_toFinset _).mpr ⟨⟨i,j,f⟩,rfl⟩

variable (c : Comparison D) [IsFiltered J]

theorem stitch {f g : apex c.source ⟶ T} (ht : flat T)
    (a : Lift c f) (b : Lift c g)
    (h : ∀ j, gen (c.legMap j ≫ f) = gen (c.legMap j ≫ g)) :
    ∃ w : ConeData (nerveDiagram D) 1, (full D).δ 1 w = a.result ∧
      (full D).δ 0 w = b.result ∧ w.tip = edge (𝟙 T) := by
  choose w l r v using fun i : Bounds J => a.compare b (window_cap i.1 i.2).some h
  let data : Local part a.result b.result T := ⟨exhaust,w,v,l,r⟩
  exact data.global_edge increasing ht

/-- Coherent maps from the colimit to a zero-differential target
are detected up to homotopy by the original legs. -/
theorem detect (ht : flat T) {f g : apex c.source ⟶ T}
    (h : ∀ j, gen (c.legMap j ≫ f) = gen (c.legMap j ≫ g)) : gen f = gen g := by
  let a := lift c f
  let b := lift c g
  obtain ⟨w,l,r,t⟩ := stitch c ht a b h
  have q : Assembly.Anchored ((full D).δ 1 a.step) := by
    rw [a.start]
    exact Assembly.anchored_of_initial c.initial
  obtain ⟨v,i,j,p⟩ := Assembly.Frame.triangle (B := full D) a.step b.step w q
    (b.start.trans a.start.symm) r.symm l.symm
  have u := gen_triangle f (𝟙 T) g v.tip
    ⟨(congrArg ConeData.tip i).trans a.over,(congrArg ConeData.tip p).trans t,
      (congrArg ConeData.tip j).trans b.over⟩
  rw [← gen_comp,comp_id] at u
  exact u.symm

end GLCFoundations.FilteredField.Windows
