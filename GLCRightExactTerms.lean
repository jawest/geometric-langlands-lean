import GLCRightExactPaths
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
variable {d : ℤ}
abbrev idx (A : Ch k) (p : ℤ) : Type u := ↥(Basis.ofVectorSpaceIndex k (A.X p))
def basis (A : Ch k) (p : ℤ) : Basis (idx A p) k (A.X p) := Basis.ofVectorSpace _ _
abbrev vec (A : Ch k) := Σ p, idx A p

theorem finite_vec (a : BoundedFiniteFieldGrading A.X) : Finite (vec A) := by
  obtain ⟨fin,lo,hi,h⟩ := a
  letI := fin
  letI (i : ℤ) : Finite (idx A i) := Module.Finite.finite_basis (basis A i)
  have bound (v : vec A) : v.1 ∈ Finset.Icc lo hi := by
    rw [Finset.mem_Icc]
    by_contra e
    letI := PerfectNerve.small (h v.1 (by omega))
    exact (basis A _).ne_zero v.2 (Subsingleton.elim _ _)
  let f (v : vec A) : Σ i : Finset.Icc lo hi, idx A i.val := ⟨⟨_,bound v⟩,v.2⟩
  let g (s : Σ i : Finset.Icc lo hi, idx A i.val) : vec A := ⟨s.1.val,s.2⟩
  have hg : Function.LeftInverse g f := fun _ => rfl
  exact Finite.of_injective f hg.injective

def get (x : Cochain A X d) (v : vec A) : X.X (v.1+d) :=
  (x.v v.1 _ rfl).hom (basis A _ v.2)

theorem get_ext {x y : Cochain A X d} (e : ∀ v, get x v = get y v) : x = y := by
  apply Cochain.ext
  rintro i j rfl
  apply ModuleCat.hom_ext
  apply (basis A i).ext
  exact fun t => e ⟨i,t⟩

def make (z : ∀ v : vec A, X.X (v.1+d)) : Cochain A X d :=
  Cochain.mk fun i j h => by
    subst j
    exact ModuleCat.ofHom ((basis A i).constr k (fun t => z ⟨i,t⟩))

theorem get_make (z : ∀ v : vec A, X.X (v.1+d)) (v : vec A) :
    get (make (d:=d) (X:=X) z) v = z v := by
  rw [get,make,Cochain.mk_v]
  exact (basis A v.1).constr_basis k _ _

theorem get_post (f : X ⟶ Y) (x : Cochain A X d) (v : vec A) :
    get (((postcompose (R:=k) (F:=A) f).f d).hom x) v = (f.f _).hom (get x v) := by
  change get (x.comp (Cochain.ofHom f) (add_zero d)) v = _
  rw [get,Cochain.comp_zero_cochain_v,Cochain.ofHom_v]
  rfl

variable [IsFiltered J] {q : Cocone D}

theorem cochain_lift (h : IsColimit q) (a : BoundedFiniteFieldGrading A.X) (x : Cochain A q.pt d) :
    ∃ r, ∃ y : Cochain A (D.obj r) d,
      ((postcompose (R:=k) (F:=A) (q.ι.app r)).f d).hom y = x := by
  letI := finite_vec a
  letI := Fintype.ofFinite (vec A)
  have one (v : vec A) : ∃ r, ∃ y : (D.obj r).X (v.1+d),
      ((q.ι.app r).f _).hom y = get x v :=
    Types.jointly_surjective_of_isColimit (level h _) (get x v)
  choose r y w using one
  obtain ⟨l,t⟩ := IsFiltered.sup_objs_exists (Finset.univ.image r)
  let f (v) : r v ⟶ l := (t (Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩)).some
  refine ⟨l,make (fun v => ((D.map (f v)).f _).hom (y v)),get_ext ?_⟩
  intro v
  rw [get_post,get_make]
  exact (congrArg (fun g => ModuleCat.Hom.hom (HomologicalComplex.Hom.f g (v.1+d)) (y v))
    (q.w (f v))).trans (w v)

end GLCFoundations.RightExact
