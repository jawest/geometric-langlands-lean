import GLCAssembleDimension

/-! # Finite colimits by induction on the dimension of the indexing shape

At stage n all simplices of dimension less than n are present. Only
finitely many new nondegenerate simplices of dimension n need attaching.
The same previous stage already exhausts the boundary of each new cell.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open scoped Classical
open Cylinder (Cell)
open Cylinder.Part (enlarge)
variable {K : SSet.{u}} {A : K.Subcomplex} {t : SimplexCategoryᵒᵖ}

open Span.Under (RightInitial)
variable [SSet.Quasicategory S] (hs : HasPushouts S) (d : K ⟶ S)

include hs in
theorem attach_list (small : Through A n) (old : HasColimit (A.ι ≫ d))
    (rim : ∀ a : (∂Δ[n] : SSet.{u}) ⟶ S, HasColimit a)
    (l : Finset (K.nonDegenerate n)) :
    ∃ C : K.Subcomplex, A ≤ C ∧ HasColimit (C.ι ≫ d) ∧
      ∀ z ∈ l, z.val ∈ C.obj _ := by
  induction l using Finset.induction_on with
  | empty => exact ⟨A,le_rfl,old,by simp⟩
  | @insert z l _ ih =>
    obtain ⟨C,hC,v,h⟩ := ih
    by_cases e : z.val ∈ C.obj _
    · refine ⟨C,hC,v,?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact e
      exact h a ha
    let c : Cell C n := ⟨z.val,e,fun lt y => hC _ (small lt y)⟩
    have u : HasColimit ((enlarge c).ι ≫ d) :=
      attach_colimit _ hs (Adjoin.pushout c) v (rim _)
    refine ⟨enlarge c,fun _ _ k => .inl (hC _ k),u,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact .inr ⟨𝟙 _,by rw [Cell.atMap,op_id,FunctorToTypes.map_id_apply]⟩
    exact .inl (h a ha)

variable {s : S _⦋0⦌} (start : RightInitial s)

include hs start in
theorem stage (n : ℕ) (fin : ∀ i, Finite (K.nonDegenerate i)) :
    ∃ A : K.Subcomplex, Through A n ∧ HasColimit (A.ι ≫ d) := by
  induction n generalizing K with
  | zero =>
    exact ⟨⊥,fun h => (Nat.not_lt_zero _ h).elim,colimit_of_iso _ (emptyIso d) start⟩
  | succ n ih =>
    obtain ⟨A,small,old⟩ := ih d fin
    have r (a : (∂Δ[n] : SSet.{u}) ⟶ S) : HasColimit a := by
      obtain ⟨B,t,k⟩ := ih a (fun i => rim_finite i n)
      exact complete a t rim_bound k
    letI : Fintype (K.nonDegenerate n) := Fintype.ofFinite _
    obtain ⟨C,hC,v,h⟩ := attach_list hs d small old r Finset.univ
    refine ⟨C,?_,v⟩
    intro m lt x
    obtain ⟨j,f,_,y,e⟩ := K.exists_nonDegenerate x
    have hj : j ≤ n := (SimplexCategory.len_le_of_epi (f := f) inferInstance).trans
      (Nat.lt_succ_iff.mp lt)
    have hy : y.val ∈ C.obj _ := by
      rcases hj.eq_or_lt with rfl|q
      · exact h y (Finset.mem_univ _)
      exact hC _ (small q _)
    exact e.symm ▸ C.map f.op hy

include hs start in
/-- The finiteness hypothesis counts all nondegenerate simplices in all
degrees, allowing arbitrary identifications between their faces. -/
theorem finite_colimit (fin : Finite (Σ n, K.nonDegenerate n)) : HasColimit d := by
  obtain ⟨n,h⟩ := Finite.exists_le (fun z : Σ m, K.nonDegenerate m => z.1)
  have f (i) : Finite (K.nonDegenerate i) :=
    Finite.of_injective (fun z => (⟨i,z⟩ : Σ n, K.nonDegenerate n))
      (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨A,t,k⟩ := stage hs d start (n+1) f
  exact complete d t (fun i z => Nat.lt_succ_of_le (h ⟨i,z⟩)) k

include hs start in
theorem boundary_colimit (a : (∂Δ[n] : SSet.{u}) ⟶ S) : HasColimit a := by
  obtain ⟨A,t,k⟩ := stage hs a start n (fun i => rim_finite i n)
  exact complete a t rim_bound k

theorem field_colimit (k : Type u) [Field k] {L : SSet.{u+1}}
    (a : L ⟶ Square.FieldNerve k) (fin : Finite (Σ n, L.nonDegenerate n)) : HasColimit a := by
  letI := (StableSquare.criterion k).quasi
  exact finite_colimit (StableSquare.span k) a (StableSquare.criterion k).initial fin

end GLCFoundations.CoherentNerve.Cocones.Assembly
