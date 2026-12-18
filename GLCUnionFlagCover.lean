import GLCUnionFlagAdvance
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Coverage
variable {X P Y : SSet.{u}} {A B D E : X.Subcomplex} {Q : P.Subcomplex}
variable {s t : SimplexCategoryᵒᵖ}

variable {J : Type u} (B : Finset J → X.Subcomplex)
variable (mono : ∀ {i j}, i ≤ j → B i ≤ B j)
variable (meet : ∀ i j, B i ⊓ B j ≤ B (i ⊓ j))

variable (localExt : ∀ i, Extends A (B i))
include mono meet localExt
theorem finite (n : ℕ) (D : X.Subcomplex) : Extends A (rank B D n) := by
  induction n generalizing D with
  | zero =>
    have no {t} (x : (rank B D 0).obj t) : False := by
      obtain ⟨_,_,_,h,_⟩ := x
      exact Nat.not_lt_zero _ h
    intro P Y _ Q w
    exact ⟨{app := fun _ x => (no x.1).elim
            naturality := fun _ _ _ => funext fun x => (no x.1).elim},
      fun {_} x h => (no ⟨x,h⟩).elim⟩
  | succ n ih =>
    intro P Y _ Q w
    obtain ⟨z,hz⟩ := ih D (w.down (grows B D n.le_succ))
    obtain ⟨v,h,_⟩ := advance B mono meet localExt ih w z hz
    exact ⟨v,h⟩

theorem cover (c : ∀ {t} (x : X.obj t), ∃ i, x ∈ (B i).obj t) : Extends A ⊤ := by
  intro P Y _ Q w
  let K := rank B ⊤
  let V n := {v : Total (K n) P Y // Fits (w.down (below B ⊤ n)) v}
  have step (n) (v : V n) : ∃ z : V (n+1), Agree z.val v.val := by
    obtain ⟨u,e,h⟩ := advance B mono meet localExt (finite B mono meet localExt n)
      (w.down (below B ⊤ _)) v.val v.property
    exact ⟨⟨u,e⟩,h⟩
  obtain ⟨v,hv⟩ := finite B mono meet localExt 0 ⊤ (w.down (below B ⊤ _))
  let f : ∀ n, V n := Nat.rec (motive := V) ⟨v,hv⟩ (fun n x => (step n x).choose)
  have l {n m} (e : n ≤ m) : Agree (f m).val (f n).val := fun {t} x h k p => by
    induction e with
    | refl => rfl
    | @step i hi ih =>
      have u : x ∈ (K i).obj t := grows B ⊤ hi t k
      exact ((step i (f i)).choose_spec _ h u p).trans (ih u)
  obtain ⟨u,e,_⟩ := collect (ι := ULift.{u} ℕ) (K := fun i => K i.down) w
    (fun i => below B ⊤ i.down) (fun {_} x _ => by
      obtain ⟨i,h⟩ := c x
      exact ⟨⟨i.card+1⟩,i,le_top,i.card.lt_succ_self,h⟩)
    (fun i => (f i.down).val) (fun _ => (f _).property)
    (fun i j => (le_total j.down i.down).elim (fun h => l h)
      (fun h x a b p => (l h x b a p).symm))
  exact ⟨u,e⟩

end Coverage
end GLCFoundations.Spaces.Subsets
