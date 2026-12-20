import GLCRightExactTerms
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open CochainComplex.HomComplex
variable [IsFiltered J] {q : Cocone D} {d : ℤ}

theorem cochain_meet (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X)
    {r s : J} (x : Cochain A (D.obj r) d) (y : Cochain A (D.obj s) d)
    (e : ((postcompose (R:=k) (F:=A) (q.ι.app r)).f d).hom x =
      ((postcompose (R:=k) (F:=A) (q.ι.app s)).f d).hom y) :
    ∃ l, ∃ (p : r ⟶ l) (v : s ⟶ l), ((postcompose (R:=k) (F:=A) (D.map p)).f d).hom x =
      ((postcompose (R:=k) (F:=A) (D.map v)).f d).hom y := by
  letI := finite_vec a
  letI := Fintype.ofFinite (vec A)
  suffices ∀ b : Finset (vec A), ∃ l, ∃ (p : r ⟶ l) (v : s ⟶ l),
      ∀ w ∈ b, ((D.map p).f (w.1+d)).hom (get x w) = ((D.map v).f _).hom (get y w) by
    obtain ⟨l,p,v,t⟩ := this Finset.univ
    exact ⟨l,p,v,get_ext (fun w => by rw [get_post,get_post,t w (Finset.mem_univ w)])⟩
  intro b
  induction b using Finset.induction_on with
  | empty =>
    obtain ⟨l,p,v,_⟩ := IsFilteredOrEmpty.cocone_objs r s
    exact ⟨l,p,v,by simp⟩
  | @insert w b _ ih =>
    obtain ⟨l,p,v,t⟩ := ih
    have z := congrArg (fun x : Cochain A q.pt d => get x w) e
    dsimp only at z
    have z' := (get_post (q.ι.app r) x w).symm.trans (z.trans (get_post (q.ι.app s) y w))
    obtain ⟨m,f,g,u⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (level h (w.1+d))
      (i:=r) (j:=s) (xi:=get x w) (xj:=get y w)).mp z'
    change ((D.map f).f _).hom (get x w) = ((D.map g).f _).hom (get y w) at u
    obtain ⟨o,a,b,ha,hb⟩ := IsFiltered.bowtie p f v g
    refine ⟨o,p ≫ a,v ≫ a,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp only [ha,hb,Functor.map_comp,comp_f,ModuleCat.hom_comp,LinearMap.comp_apply,u]
    simp only [Functor.map_comp,comp_f,ModuleCat.hom_comp,LinearMap.comp_apply,t i hi]

def raw (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X) :
    IsColimit ((mappingInTarget k A).mapCocone q) := by
  apply HomologicalComplex.isColimitOfEval
  intro d
  let E := eval (ModuleCat.{u} k) (ComplexShape.up ℤ) d
  let G := CategoryTheory.forget (ModuleCat.{u} k)
  let R := (D ⋙ mappingInTarget k A) ⋙ E
  letI : ReflectsColimit R G := reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects G
  apply Nonempty.some
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨i,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨j,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨l,p,v,w⟩ := cochain_meet h a (d:=d) (r:=i) (s:=j) f g e
    exact (Types.Quot.map_ι (F:=R ⋙ G) (f:=p) f).symm.trans
      ((congrArg (Types.Quot.ι (R ⋙ G) l) w).trans (Types.Quot.map_ι (F:=R ⋙ G) (f:=v) g))
  intro x
  obtain ⟨i,y,t⟩ := cochain_lift h a (d:=d) x
  exact ⟨Types.Quot.ι (R ⋙ G) i y,t⟩

end GLCFoundations.RightExact
