import GLCPerfCriterion

/-! # Closure for every ambient universal square with the specified perfect legs

The apex comparison edge is a quasi-isomorphism. This permits the given
square itself, including its diagonal and both homotopies, to factor.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve
variable {k : Type u} [Field k]
local notation "V" => ModuleCat k
local notation "Ch" => SquareTotal.Ch k
open SimplicialCategory Square
open scoped ZeroObject
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "N" => Square.FieldNerve k
variable {A B C : CochainComplex (ModuleCat.{u} k) ℤ}

theorem invariant (f : A ⟶ B) [QuasiIso f] :
    Good A ↔ Good B :=
  boundedFiniteFieldGrading_congr (fun i => asIso (HomologicalComplex.homologyMap f i))

theorem replete (e : N _⦋1⦌) (h : IsIso (Cylinder.classOf N e)) :
    eligible ((N).δ 1 e) ↔ eligible ((N).δ 0 e) := by
  letI := (apex_quasiIso k e).mp h
  exact invariant (CoherentNerve.arrow (C := Ch) e)

theorem middle_corner (t : N _⦋2⦌) :
    eligible ((N).δ 0 ((N).δ 2 t)) ↔ eligible ((N).δ 1 ((N).δ 0 t)) := Iff.rfl

theorem edgeTriangle {X Y : SSet.{u}} (p : X ⟶ Y) (t : X _⦋2⦌) (j : Fin 3) :
    p.app _ (X.δ j t) = Y.δ j (p.app _ t) :=
  FunctorToTypes.naturality _ _ p (SimplexCategory.δ j).op t

variable {a b : (nerve k) _⦋1⦌} {Q : Diagram (Square.FieldNerve k)}

theorem ambient_pushout (s : Starts Q ((inclusion k).app _ a) ((inclusion k).app _ b))
    (q : Square.IsPushout Q) :
    ∃ R : Diagram (nerve k), R ≫ inclusion k = Q ∧ Square.IsPushout R := by
  have eq : (nerve k).δ 1 a = (nerve k).δ 1 b := by
    apply embedding.inj
    rw [edge_face,edge_face,← s.1,← s.2]
    have d (x : N _⦋2⦌) : (N).δ 1 ((N).δ 1 x) = (N).δ 1 ((N).δ 2 x) :=
      congrFun ((N).δ_comp_δ_self (i := (1 : Fin 2))) x
    rw [← d,← d,diagonal]
  obtain ⟨T,t,_,u⟩ := pushout a b eq
  have t' : Starts (T ≫ inclusion k) ((inclusion k).app _ a) ((inclusion k).app _ b) :=
    ⟨(edgeTriangle (inclusion k) (lo T) 2).symm.trans (congrArg _ t.1),
     (edgeTriangle (inclusion k) (hi T) 2).symm.trans (congrArg _ t.2)⟩
  obtain ⟨x,y,h⟩ := post_exists t' s u
  have apex : eligible ((N).δ 0 ((N).δ 0 (lo Q))) := by
    rw [← h.endL]
    have r := (field_pushout_test k h u).mp q
    have e : eligible ((N).δ 0 ((N).δ 0 ((N).δ 3 x))) := by
      rw [h.startL]
      exact (lo T).property 2
    exact (invariant (CoherentNerve.arrow (C := Ch) (tip x))).mp e
  obtain ⟨R,z⟩ := lift_square eligible Q
    (by rw [s.1]; exact endpoints a 0) (by rw [s.1]; exact endpoints a 1)
    (by rw [s.2]; exact endpoints b 1) apex
  exact ⟨R,z,(pushout_iff R).mpr (z.symm ▸ q)⟩

theorem ambient_pullback (s : Ends Q ((inclusion k).app _ a) ((inclusion k).app _ b))
    (q : Square.IsPullback Q) :
    ∃ R : Diagram (nerve k), R ≫ inclusion k = Q ∧ Square.IsPullback R := by
  have eq : (nerve k).δ 0 a = (nerve k).δ 0 b := by
    apply embedding.inj
    rw [edge_face,edge_face,← s.1,← s.2]
    have d (x : N _⦋2⦌) : (N).δ 0 ((N).δ 0 x) = (N).δ 0 ((N).δ 1 x) :=
      congrFun ((N).δ_comp_δ_self (i := (0 : Fin 2))) x
    rw [d,d,diagonal]
  obtain ⟨T,t,_,u⟩ := pullback a b eq
  have t' : Ends (T ≫ inclusion k) ((inclusion k).app _ a) ((inclusion k).app _ b) :=
    ⟨(edgeTriangle (inclusion k) (lo T) 0).symm.trans (congrArg _ t.1),
     (edgeTriangle (inclusion k) (hi T) 0).symm.trans (congrArg _ t.2)⟩
  obtain ⟨x,y,h⟩ := pre_exists s t' u
  have apex : eligible ((N).δ 1 ((N).δ 2 (lo Q))) := by
    rw [← h.startL]
    have r := (field_pullback_test k h u).mp q
    have e : eligible ((N).δ 1 ((N).δ 2 ((N).δ 0 x))) := by
      rw [h.endL]
      exact (lo T).property 0
    exact (invariant (CoherentNerve.arrow (C := Ch) (root x))).mpr e
  obtain ⟨R,z⟩ := lift_square eligible Q apex
    (by rw [middle_corner,s.1]; exact endpoints a 0)
    (by rw [middle_corner,s.2]; exact endpoints b 0)
    (by rw [s.1]; exact endpoints a 1)
  exact ⟨R,z,(pullback_iff R).mpr (z.symm ▸ q)⟩

end GLCFoundations.PerfectNerve
