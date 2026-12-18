import GLCSubstageGenerate
import GLCSubstageDiagram
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}

/-- A finite set of generators for each nonzero term suffices. -/
theorem presentation (S : Stage X) : ∃ s, generated s = S := by
  choose b hb e using fun i => Submodule.fg_def.mp (Module.Finite.iff_fg.mp (S.finite i))
  let u (i : ℤ) := (fun x => (⟨i,x⟩ : VectorAt X)) '' b i
  have fin := S.support.biUnion (t := u) (fun i _ => (hb i).image _)
  refine ⟨fin.toFinset,le_antisymm ((generated_le _ S).mpr ?_) ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (fin.mem_toFinset.mp hx)
    obtain ⟨_,y,hy,rfl⟩ := Set.mem_iUnion.mp hi
    change y ∈ S.W i
    rw [← e]
    exact Submodule.subset_span hy
  intro i
  by_cases h : S.W i = ⊥
  · rw [h]; exact bot_le
  rw [← e i]
  apply Submodule.span_le.mpr
  intro x hx
  exact contains (fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,
    Set.mem_iUnion.mpr ⟨h,⟨x,hx,rfl⟩⟩⟩))

theorem exhaust (i : ℤ) (x : X.X i) :
    ∃ S : Stage X, x ∈ S.W i :=
  ⟨generated {⟨i,x⟩},contains (Finset.mem_singleton_self _)⟩

theorem union_eq (X : Ch k) (i : ℤ) : (⨆ S : Stage X, S.W i) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨S,h⟩ := exhaust (X := X) i x
  exact (le_iSup (fun T : Stage X => T.W i) S) h

theorem linear_bound {V : ModuleCat.{u} k} [FiniteDimensional k V] (i : ℤ) (f : V ⟶ X.X i) :
    ∃ S : Stage X, ∀ x, f.hom x ∈ S.W i := by
  obtain ⟨b,hb,e⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := k) (M := V))
  let u := hb.image (fun x => (⟨i,f.hom x⟩ : VectorAt X))
  let S := generated u.toFinset
  have a : ⊤ ≤ (S.W i).comap f.hom := by
    rw [← e]
    apply Submodule.span_le.mpr
    exact fun x hx => contains (u.mem_toFinset.mpr ⟨x,hx,rfl⟩)
  exact ⟨S,fun x => a (Submodule.mem_top (x := x))⟩

theorem finite_bound {V : ℤ → ModuleCat.{u} k} (a : BoundedFiniteFieldGrading V)
    (f : ∀ i, V i ⟶ X.X i) :
    ∃ S : Stage X, ∀ i x, (f i).hom x ∈ S.W i := by
  obtain ⟨fin,l,r,h⟩ := a
  letI := fin
  choose S e using fun i => linear_bound (X := X) i (f i)
  refine ⟨(Finset.Icc l r).sup S,fun i x => ?_⟩
  by_cases t : i ∈ Finset.Icc l r
  · exact (Stage.le_def.mp (Finset.le_sup (f := S) t) i) (e i x)
  rw [Finset.mem_Icc] at t
  rw [(h i (by omega)).eq_of_src (f i) 0]
  exact zero_mem _

theorem factor (a : BoundedFiniteFieldGrading A.X) (f : A ⟶ X) :
    ∃ S : Stage X, ∃ g : A ⟶ obj S, g ≫ inc S = f := by
  obtain ⟨S,h⟩ := finite_bound (X := X) a f.f
  exact ⟨S,lift S f h,lift_inc _ _ _⟩

theorem eventual {S T : Stage X} (f : A ⟶ obj S) (g : A ⟶ obj T) :
    f ≫ inc S = g ≫ inc T ↔
      f ≫ incl (show S ≤ S ⊔ T from le_sup_left) =
      g ≫ incl (show T ≤ S ⊔ T from le_sup_right) := by
  rw [← cancel_mono (inc (S ⊔ T)),assoc,assoc,incl_inc,incl_inc]

end GLCFoundations.FiniteSubcomplex
