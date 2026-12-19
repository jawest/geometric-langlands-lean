import GLCWideBased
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

open FieldStages.Weights.Telescope.Idem.Transfer (criterion)
open FieldStages.Weights.Telescope.Compact (push pull interchange)
variable [IsFiltered J]

/-- The universal property in the full field cocone category is equivalent
to the ordinary colimit property of the induced graded legs. -/
theorem field_iff (x : ConeData g 0) :
    IsColimitVertex g x ↔ ∀ n, Nonempty (IsColimit (result x n)) := by
  refine ⟨fun h n => ⟨classes h n⟩,fun h => ?_⟩
  obtain ⟨z,hz⟩ := Assembly.Union.Tower.lifted_colimit (K := nerve J) g
  obtain ⟨a,s,t⟩ := Square.initial_edge hz x
  obtain ⟨f,e⟩ := chain_of_edge (X := tip z) (Y := tip x) a.tip
    ((congrArg ConeData.tip s).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip t).trans (simplicialNerveVertices.injective rfl))
  rw [criterion hz s t,e,Square.apex_quasiIso k,arrow_edge,quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let c := classes hz n
  let r := c.coconePointUniqueUpToIso (h n).some
  have eq : homologyMap f n = r.hom := by
    apply c.hom_ext
    intro j
    obtain ⟨u,l,m⟩ := readPost (vertex j) s t e
    have v : inc x j = u := edge_injective ((leg_exists x (vertex j)).choose_spec.symm.trans l)
    have p : homologyMap (inc z j) n ≫ homologyMap f n = homologyMap (inc x j) n := by
      rw [v,← homologyMap_comp,((mappingGen_eq_iff k _ _).mp m).some.homologyMap_eq]
    exact p.trans (c.fac (result x n) j).symm
  rw [eq]
  infer_instance

def sourceMap (g : shape J ⟶ ambient k) (n : ℕ) (f : A ⟶ B) :
    system g n B ⟶ system g n A where
  app j := pull n f (stage g j)
  naturality _ _ a := interchange n f (along g a)

theorem natural {x : ConeData g 0} (h : IsColimitVertex g x) (n : ℕ)
    (a : PerfectNerve.Good A) (b : PerfectNerve.Good B) (f : A ⟶ B) :
    colimMap (sourceMap g n f) ≫ (comparison h n a).hom =
      (comparison h n b).hom ≫ pull n f (tip x) := by
  apply colimit.hom_ext
  intro i
  rw [ι_colimMap_assoc,on_leg,← assoc,on_leg]
  exact (interchange n f (inc x i)).symm

open SpaceBridge (Based)
open Moore

/-- Equalize in a single later stage with a single transition, even for
parallel arrows. Only the boundary of the square is prescribed. -/
theorem same_loop {x : ConeData g 0} (h : IsColimitVertex g x)
    (a : PerfectNerve.Good A) (y z : loops A (stage g i)) :
    Based (send A (inc x i) y) (send A (inc x i) z) ↔
    ∃ l, ∃ f : i ⟶ l, Based (send A (along g f) y) (send A (along g f) z) := by
  simp only [square,action]
  exact Types.FilteredColimit.isColimit_eq_iff' (erase (mapping_colimit h 1 a)) (i := i)
    (edgeClass _ y) (edgeClass _ z)

theorem lift_vertex {x : ConeData g 0} (h : IsColimitVertex g x)
    (a : PerfectNerve.Good A) (v : ((maps A).obj (tip x)) _⦋0⦌) :
    ∃ i, ∃ y : ((maps A).obj (stage g i)) _⦋0⦌,
      ∃ e : ((maps A).obj (tip x)) _⦋1⦌,
        (((maps A).obj (tip x)).δ 1).hom e = (Spaces.post A (inc x i)).app _ y ∧
        (((maps A).obj (tip x)).δ 0).hom e = v := by
  obtain ⟨i,c,p⟩ := mapping_lift h 0 a (vertexClass _ v)
  obtain ⟨y,rfl⟩ := vertexClass_surjective ((maps A).obj (stage g i)) c
  refine ⟨i,y,(vertexClass_eq_iff_edge _ _ _).mp ?_⟩
  exact p.symm.trans (vertexClass_naturality _ ((maps A).map (inc x i)) y)

end GLCFoundations.FilteredField.Wide
