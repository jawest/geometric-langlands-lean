import GLCChartColimitSlice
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

open CoherentNerve.Reflection (reverse_face reverse_quasi unreverse)
open CoherentNerve.Span (reverse)

theorem point_test [SSet.Quasicategory X] {x : X _⦋0⦌} (a : ConeData (pt x) 0) :
    IsColimitVertex (pt x) a ↔ Witness X (read a) := by
  have v : X.δ 1 (read a) = x := by
    have h := read_base (d:=pt x) a
    rw [show front 0 0 = SimplexCategory.δ (1 : Fin 2)
      from by ext i : 3;fin_cases i;rfl] at h
    exact h.trans ((SSet.yonedaEquiv (X:=X) (n:=⦋0⦌)).apply_symm_apply x)
  let e := read a
  have q : ∀ (b : X _⦋0⦌) (c : ConeData (pt b) 0), X.δ 1 e = b → read c = e →
      (IsColimitVertex (pt b) c ↔ Witness X e) := by
    rintro _ c rfl h
    rw [show c = pointCone e from read_inj (h.trans (point_read _).symm)]
    exact test (𝟙 X) (by intro n i _ w t u;exact ⟨t,u,rfl⟩) e
  exact q _ a v rfl

theorem post [SSet.Quasicategory X] (t : X _⦋2⦌) (w : Witness X (X.δ 0 t)) :
    Witness X (X.δ 2 t) ↔ Witness X (X.δ 1 t) := by
  obtain ⟨a,h⟩ := triangle t
  obtain ⟨i,j,r⟩ := point_faces a
  rw [h] at i j r
  rw [← i,← j,← point_test,← point_test]
  exact SpaceBridge.initial_iff _ (target_lifts _) a (show Witness X a.tip from r.symm ▸ w)

theorem flip (e : X _⦋1⦌) : Witness (reverse X) e ↔ Witness X e :=
  ⟨fun h => FiniteSubcomplex.Envelope.witness_map (unreverse X).hom
    (Cylinder.witness_reverse (X:=reverse X) e h),Cylinder.witness_reverse e⟩

/-- Cancel the first short edge, with actual inverse triangles. -/
theorem pre [SSet.Quasicategory X] (t : X _⦋2⦌) (w : Witness X (X.δ 2 t)) :
    Witness X (X.δ 0 t) ↔ Witness X (X.δ 1 t) := by
  letI := reverse_quasi X
  have v := post (X:=reverse X) t (by rw [reverse_face]; exact Cylinder.witness_reverse _ w)
  rw [reverse_face,reverse_face,flip,flip] at v
  exact v

end GLCFoundations.ChartColimit
