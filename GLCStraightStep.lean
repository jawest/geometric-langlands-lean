import GLCStraightSquare
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}

theorem left (p : X ⟶ Y) [HomotopicalAlgebra.Fibration p] : Cylinder.Left p := by
  intro m i a d h
  let sq : CommSq a Λ[m+1,i.castSucc].ι p d := ⟨h⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

variable (A : P.Subcomplex) (a : P ⟶ space r)
def Good (i : ℕ) (l : P ⊗ I ⟶ Z i) : Prop :=
  endpoint P 0 ≫ l = leg a i ∧ Fixed A l

def Tile (i : ℕ) (l : P ⊗ I ⟶ Z i) (c : P ⊗ I ⟶ Z (i+1))
    (H : (P ⊗ I) ⊗ I ⟶ Z i) : Prop :=
  endpoint _ 0 ≫ H = l ∧ endpoint _ 1 ≫ H = c ≫ r i ∧
  endpoint P 0 ▷ I ≫ H = watch a i ∧
  endpoint P 1 ▷ I ≫ H = fst P ≫ endpoint P 1 ≫ l ∧
  ∀ t (x : A.obj t) u v, H.app t ((x.val,u),v) = (leg a i).app t x.val

/-- Fill three sides of a square, then lift the free edge through
the next restriction fibration, relative to the subcomplex. -/
theorem advance (i : ℕ) [SSet.KanComplex (Z i)] [HomotopicalAlgebra.Fibration (r i)]
    (old : Fixed A (watch a i)) (l : P ⊗ I ⟶ Z i) (hl : Good A a i l) :
    ∃ c, Good A a (i+1) c ∧ ∃ H, Tile A a i l c H := by
  obtain ⟨H,h0,hb,ht,hA⟩ := square A l (watch a i) hl.1 hl.2 old
  let b := endpoint _ 1 ≫ H
  have e (t) x : (r i).app t ((leg a (i+1)).app t x) = b.app t (x,clock t 0) :=
    (congrFun (NatTrans.congr_app (seam a i) t) x).symm.trans
      (congrFun (NatTrans.congr_app hb t) (x,clock t 1)).symm
  have fixed (t) (x : A.obj t) j :
      (r i).app t ((leg a (i+1)).app t x.val) = b.app t (x.val,j) :=
    (e t x.val).trans ((hA t x (clock t 0) (clock t 1)).trans (hA t x j (clock t 1)).symm)
  obtain ⟨c,hc,hf,hg⟩ := Cylinder.lift (left (r i)) A b (leg a (i+1))
    (fst _ ≫ A.ι ≫ leg a (i+1)) e fixed (fun _ _ => rfl)
  exact ⟨c,⟨NatTrans.ext (funext fun t => funext (hf t)),fun t x j =>
    (hg t x j).trans (hf t x.val).symm⟩, H,h0,hc.symm,hb,ht,fun t x u v =>
      (hA t x u v).trans (congrFun (NatTrans.congr_app hl.1 t) x.val)⟩

theorem assemble (hk : ∀ i, SSet.KanComplex (Z i))
    (hp : ∀ i, HomotopicalAlgebra.Fibration (r i)) (old : ∀ i, Fixed A (watch a i)) :
    ∃ (l : ∀ i, P ⊗ I ⟶ Z i) (H : ∀ i, (P ⊗ I) ⊗ I ⟶ Z i),
      ∀ i, Tile A a i (l i) (l (i+1)) (H i) := by
  let V (i) := {l // Good A a i l}
  have step (i) (x : V i) := @advance _ _ r A a i (hk i) (hp i) (old i) x.val x.property
  let next (i) (x : V i) : V (i+1) := ⟨(step i x).choose,(step i x).choose_spec.1⟩
  let z : V 0 := ⟨fst _ ≫ leg a 0,rfl,fun _ _ _ => rfl⟩
  let l : ∀ i, V i := Nat.rec (motive := V) z next
  have h (i) : ∃ H, Tile A a i (l i).val (l (i+1)).val H := by
    rw [show l (i+1) = next i (l i) from rfl]
    exact (step i (l i)).choose_spec.2
  exact ⟨fun i => (l i).val,fun i => (h i).choose,fun i => (h i).choose_spec⟩

end GLCFoundations.Spaces.Straight
