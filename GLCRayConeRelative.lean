import GLCRungsTest
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.RayCone
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FieldStages.Weights.Telescope (naturals inclusion generator)
open PathExtension EndpointPath
open Rungs (Resolution colored blank)
variable {K S U : SSet.{u+1}} {n : ℕ}

/-- A simplicial homotopy over the common map to S, with the full
simplicial parameter M. -/
def Relative {M E : SSet.{u+1}} (p : E ⟶ S) (a b : M ⟶ E) : Prop :=
  ∃ H : M ⊗ I ⟶ E, endpoint _ 0 ≫ H = a ∧ endpoint _ 1 ≫ H = b ∧
    H ≫ p = hold M ≫ a ≫ p

variable {M E D X : SSet.{u+1}}

theorem relative_lift {p : E ⟶ D} (hp : Covers p) {a b : M ⟶ E}
    {q : D ⟶ S} (h : Relative q (a ≫ p) (b ≫ p)) : Relative (p ≫ q) a b := by
  obtain ⟨H,l,r,e⟩ := h
  let f : Fin 2 → (M ⟶ E) := Fin.cases a (fun _ => b)
  obtain ⟨W,t,j⟩ := hp.cylinder H f (by
    intro i
    fin_cases i
    · exact l.symm
    exact r.symm)
  exact ⟨W,j 0,j 1,by rw [←assoc,t,e,assoc]⟩

theorem relative_equal {p : E ⟶ D} (hp : Covers p) {a b : M ⟶ E}
    (e : a ≫ p = b ≫ p) : Relative p a b := by
  let f : Fin 2 → (M ⟶ E) := Fin.cases a (fun _ => b)
  obtain ⟨H,t,j⟩ := hp.cylinder (hold M ≫ a ≫ p) f (by
    intro i
    fin_cases i
    · rfl
    exact e.symm)
  exact ⟨H,j 0,j 1,t⟩

theorem Relative.pre {p : E ⟶ S} {a b : M ⟶ E} (h : Relative p a b)
    (f : X ⟶ M) : Relative p (f ≫ a) (f ≫ b) := by
  obtain ⟨H,l,r,e⟩ := h
  refine ⟨(f ▷ I) ≫ H,?_,?_,?_⟩
  · rw [←assoc,show endpoint _ 0 ≫ (f ▷ I) = f ≫ endpoint _ 0 from rfl,assoc,l]
  · rw [←assoc,show endpoint _ 1 ≫ (f ▷ I) = f ≫ endpoint _ 1 from rfl,assoc,r]
  rw [assoc,e];rfl

theorem Relative.post {p : E ⟶ S} {a b : M ⟶ E} (h : Relative p a b)
    (f : E ⟶ D) (q : D ⟶ U) (g : S ⟶ U) (v : f ≫ q = p ≫ g) :
    Relative q (a ≫ f) (b ≫ f) := by
  obtain ⟨H,l,r,e⟩ := h
  refine ⟨H ≫ f,by rw [←assoc,l],by rw [←assoc,r],?_⟩
  rw [assoc,v,←assoc,e]
  simp only [assoc,v]

theorem label_homotopy [SSet.Quasicategory S] (d : K ⟶ S) :
    let g := Rungs.forget K ≫ d
    let b := Cocones.restrict (d:=d) (Rungs.forget K) rfl
    let f := Cocones.restrict (d:=g) (blank K) (e:=d) rfl
    Relative (target g) (𝟙 _) (f ≫ b) := by
  intro g b f
  let L := colored K
  let m := hold L ≫ g
  let r (i : Fin 2) := Cocones.restrict (d:=m) (endpoint L i) (e:=g) rfl
  let l := Cocones.restrict (d:=g) (hold L) rfl
  let j := Cocones.restrict (d:=g) (Rungs.fade K) (e:=m) rfl
  have c : Covers (r 1) := FiniteSubcomplex.Envelope.covers
    (FilteredField.Capped.endClosure L) rfl
  exact (relative_equal c (a:=l) (b:=j) rfl).post (r 0) (target g) (target g) rfl

end GLCFoundations.RayCone
