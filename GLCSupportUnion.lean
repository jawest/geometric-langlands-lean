import GLCSupportUniform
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

variable (A : Ch k)

/-- The literal union of the stage images inside the actual mapping space.
It can be proper even for a contractible source. -/
def part : ((functor A).obj (∐ F)).Subcomplex where
  obj i := {x | ∃ s, ∃ y, (put F A s).app i y = x}
  map θ := by
    rintro x ⟨s,y,rfl⟩
    exact ⟨s,_,congrFun ((put F A s).naturality θ) y⟩

abbrev small := (part F A).toSSet
abbrev comparison : small F A ⟶ (functor A).obj (∐ F) := (part F A).ι

def enter (s : Finset J) : (functor A).obj ((diagram F).obj s) ⟶ small F A where
  app i x := ⟨(put F A s).app i x,s,x,rfl⟩
  naturality _ _ θ := by funext x; exact Subtype.ext (congrFun ((put F A s).naturality θ) x)

theorem enter_comp (s : Finset J) : enter F A s ≫ comparison F A = put F A s := rfl

theorem step {s t : Finset J} (e : s ⟶ t) :
    (functor A).map ((diagram F).map e) ≫ enter F A t = enter F A s := by
  rw [← cancel_mono (comparison F A),assoc,enter_comp,enter_comp,put,put,← Functor.map_comp]
  exact congrArg (fun f => (functor A).map f) ((coc F).w e)

def smallCone : Cocone (diagram F ⋙ functor A) where
  pt := small F A
  ι := { app := enter F A
         naturality := fun _ _ e => (step F A e).trans (comp_id _).symm }

def smallColimit : IsColimit (smallCone F A) := by
  apply evaluationJointlyReflectsColimits
  intro i
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj i
  let G := functor A ⋙ E
  let D := diagram F ⋙ G
  apply Nonempty.some
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨s,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨t,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    have r : D.map (FieldStages.left s t) f = D.map (FieldStages.right s t) g :=
      (eventual_element F G (s := s) (t := t) f g).mp (congrArg Subtype.val e)
    exact (Types.Quot.map_ι (F := D) (f := FieldStages.left s t) f).symm.trans
      ((congrArg (Types.Quot.ι D _) r).trans
        (Types.Quot.map_ι (F := D) (f := FieldStages.right s t) g))
  intro x
  obtain ⟨s,y,e⟩ := x.property
  exact ⟨Types.Quot.ι D s y,Subtype.ext e⟩

theorem small_uniform {K : SSet.{u}} (fin : Finite (Σ m, K.nonDegenerate m))
    (f : K ⟶ small F A) :
    ∃ s, ∀ t, s ≤ t → f ≫ comparison F A ≫ takeAt F A t ≫ enter F A t = f := by
  choose c y h using fun z : Σ m, K.nonDegenerate m => (f.app _ z.2.val).property
  letI := Fintype.ofFinite (Σ m, K.nonDegenerate m)
  refine ⟨Finset.univ.sup c,fun b e => ?_⟩
  apply NatTrans.ext
  funext i x
  obtain ⟨m,g,_,v,r⟩ := K.exists_nonDegenerate (n := i.unop.len) x
  let z : Σ m, K.nonDegenerate m := ⟨m,v⟩
  let w := f ≫ comparison F A ≫ takeAt F A b ≫ enter F A b
  have l : w.app _ v.val = f.app _ v.val := by
    have d : (enter F A (c z)).app _ (y z) = f.app _ v.val := Subtype.ext (h z)
    let u := homOfLE (le_trans (Finset.le_sup (f := c) (Finset.mem_univ z)) e)
    change (comparison F A ≫ takeAt F A b ≫ enter F A b).app _ (f.app _ v.val) = _
    rw [← d]
    change (enter F A (c z) ≫ comparison F A ≫ takeAt F A b ≫ enter F A b).app _ (y z) = _
    rw [← assoc,enter_comp,← assoc,agreeAt F (leOfHom u),step]
  rw [r]
  exact (congrFun (w.naturality g.op) v.val).trans
    ((congrArg ((small F A).map g.op) l).trans (congrFun (f.naturality g.op) v.val).symm)

end GLCFoundations.FieldStages.Weights.FiniteSupport
