import GLCChartColimitEdge
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

theorem triangle (t : X _⦋2⦌) :
    ∃ a : ConeData (pt (X.δ 1 (X.δ 2 t))) 1, read a = t := by
  refine ⟨pack _ t ?_,read_pack _ _ _⟩
  rw [pt,Equiv.apply_symm_apply]
  rw [show front 0 1 = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)
    from by ext i : 3;fin_cases i;rfl,op_comp,FunctorToTypes.map_comp_apply]
  rfl

theorem comparison (e : X _⦋1⦌) :
    ∃ a : ConeData (pt (X.δ 1 e)) 1,
      (under _).δ 1 a = lastCone (pt (X.δ 1 e)) ∧
      (under _).δ 0 a = pointCone e ∧ a.tip = e := by
  have u := Fixed.face0 X e 2
  change X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e) at u
  have v : X.δ 1 (X.δ 2 (X.σ 0 e)) = X.δ 1 e :=
    (congrArg (X.δ 1) u).trans (Fixed.reflexive _ _ _)
  have q := triangle (X.σ 0 e)
  rw [v] at q
  obtain ⟨a,h⟩ := q
  obtain ⟨r,l,b⟩ := point_faces a
  rw [h] at r l b
  exact ⟨a,read_inj (r.trans (u.trans (last_read _).symm)),
    read_inj (l.trans ((Fixed.face0 _ _ 1).trans (point_read _).symm)),
    b.trans (Fixed.face0 _ _ 0)⟩

/-- Full category of extensions with a fixed first cocone. -/
def Universal (e : X _⦋1⦌) := IsColimitVertex (pt (X.δ 1 e)) (pointCone e)

theorem test [SSet.Quasicategory X] (p : X ⟶ S) (h : BeforeLast p) (e : X _⦋1⦌) :
    Universal e ↔ Witness S (p.app _ e) := by
  obtain ⟨a,i,j,l⟩ := comparison e
  have m := test_edge (target _ ≫ p) (compose (target_lifts _) h) a
    (by rw [i]; exact simplex_colimit _)
  change RightInitial ((under _).δ 0 a) ↔ Witness S (p.app _ a.tip) at m
  rw [j,l] at m
  exact m

theorem criterion [SSet.Quasicategory S] {d : K ⟶ S} (c : ConeData d 1) :
    Universal (X:=under d) c ↔ Witness S c.tip := by
  letI := under_quasi d
  exact test _ (target_lifts d) c

end GLCFoundations.ChartColimit
