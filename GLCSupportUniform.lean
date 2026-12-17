import GLCSupportColimit
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

variable {K L : SSet.{u}} {s t : Finset J}
abbrev put (A : Ch k) (s : Finset J) := (functor A).map (inc F s)
abbrev takeAt (A : Ch k) (s : Finset J) := (functor A).map (cut F s)

theorem put_take (A : Ch k) (s : Finset J) : put F A s ≫ takeAt F A s = 𝟙 _ := by
  rw [put,takeAt,← Functor.map_comp,inc_cut,CategoryTheory.Functor.map_id]

theorem agreeAt (h : s ≤ t) :
    put F A s ≫ takeAt F A t = (functor A).map ((diagram F).map (homOfLE h)) := by
  have e : (diagram F).map (homOfLE h) ≫ inc F t = inc F s := (coc F).w _
  rw [put,takeAt,← Functor.map_comp,← e,assoc,inc_cut,comp_id]

theorem eventual_parameter (f : K ⟶ (functor A).obj ((diagram F).obj s))
    (g : K ⟶ (functor A).obj ((diagram F).obj t)) :
    f ≫ put F A s = g ≫ put F A t ↔
    f ≫ (functor A).map ((diagram F).map (FieldStages.left s t)) =
    g ≫ (functor A).map ((diagram F).map (FieldStages.right s t)) :=
  eventual (functor A) (coproductIsCoproduct F) f g

theorem simplex (a : BoundedFiniteFieldGrading A.X) {i : SimplexCategoryᵒᵖ}
    (x : ((functor A).obj (∐ F)).obj i) :
    ∃ s, ∀ t, s ≤ t → (takeAt F A t ≫ put F A t).app i x = x := by
  obtain ⟨s,y,e⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj i) (spaceColimit F a)) x
  change (put F A s).app i y = x at e
  refine ⟨s,fun t h => ?_⟩
  rw [← e]
  change (put F A s ≫ takeAt F A t ≫ put F A t).app _ y = _
  rw [put,takeAt,put,← Functor.map_comp,← Functor.map_comp,inc_fix F h]

/-- All faces, degeneracies and higher tracks of a finite parameter
factor through one stage. The canonical factor uses projection. -/
theorem uniform (a : BoundedFiniteFieldGrading A.X)
    (fin : Finite (Σ m, K.nonDegenerate m)) (f : K ⟶ (functor A).obj (∐ F)) :
    ∃ s, ∀ t, s ≤ t → f ≫ takeAt F A t ≫ put F A t = f := by
  choose c hc using fun z : Σ m, K.nonDegenerate m => simplex F a (f.app _ z.2.val)
  letI := Fintype.ofFinite (Σ m, K.nonDegenerate m)
  refine ⟨Finset.univ.sup c,fun b h => ?_⟩
  apply NatTrans.ext
  funext i x
  obtain ⟨m,g,_,y,e⟩ := K.exists_nonDegenerate (n := i.unop.len) x
  let r := f ≫ takeAt F A b ≫ put F A b
  have l : r.app _ y.val = f.app _ y.val :=
    hc ⟨m,y⟩ b (le_trans (Finset.le_sup (f := c) (Finset.mem_univ _)) h)
  rw [e]
  exact (congrFun (r.naturality g.op) y.val).trans
    ((congrArg (((functor A).obj (∐ F)).map g.op) l).trans (congrFun (f.naturality g.op) y.val).symm)

/-- A prescribed restriction at an earlier stage is retained. No
finiteness or monicity is required on the parameter map. -/
theorem relative (a : BoundedFiniteFieldGrading A.X)
    (fin : Finite (Σ m, K.nonDegenerate m)) (f : K ⟶ (functor A).obj (∐ F))
    (j : L ⟶ K) (g : L ⟶ (functor A).obj ((diagram F).obj s)) (w : j ≫ f = g ≫ put F A s) :
    ∃ b, ∀ t, b ≤ t → ∃ h : s ≤ t, ∃ y : K ⟶ (functor A).obj ((diagram F).obj t),
      y ≫ put F A t = f ∧ j ≫ y = g ≫ (functor A).map ((diagram F).map (homOfLE h)) := by
  obtain ⟨b,h⟩ := uniform F a fin f
  refine ⟨s ⊔ b,fun t e => ⟨le_trans le_sup_left e,f ≫ takeAt F A t,?_,?_⟩⟩
  · rw [assoc,h t (le_trans le_sup_right e)]
  rw [← assoc,w,assoc,agreeAt F (le_trans le_sup_left e)]

end GLCFoundations.FieldStages.Weights.FiniteSupport
