import GLCNeighborhoodCells
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Neighborhood
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Rungs (Cell Core FiniteCones hull)
variable {K L P : SSet.{u+1}} {n m : ℕ} {A B : K.Subcomplex}

/-- In particular every horn has finite core, including all its lower faces. -/
theorem sub_simplex (D : (Δ[n] : SSet.{u+1}).Subcomplex) : Finite (Core (D : SSet)) := by
  letI := Rungs.operators
  letI each (i : ℕ) : Finite ((D : SSet).nonDegenerate i) :=
    Finite.of_injective (β:=(⦋i⦌ ⟶ ⦋n⦌)) (fun x : (D : SSet).nonDegenerate i => (x.val.val.down : ⦋i⦌ ⟶ ⦋n⦌))
      (fun _ _ h => Subtype.ext (Subtype.ext (ULift.ext _ _ h)))
  have bound (i : ℕ) (x : (D : SSet).nonDegenerate i) : i ≤ n := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      have inj : Function.Injective (x.val.val.down.toOrderHom : Fin (i+2) → Fin (n+1)) := by
        apply Classical.byContradiction
        intro h
        obtain ⟨j,f,e⟩ := SimplexCategory.eq_σ_comp_of_not_injective x.val.val.down h
        have r : x.val = (D : SSet).σ j ((D : SSet).δ j.castSucc x.val) := by
          apply Subtype.ext
          apply ULift.ext
          change x.val.val.down = SimplexCategory.σ j ≫ SimplexCategory.δ j.castSucc ≫ x.val.val.down
          rw [e,← assoc (SimplexCategory.δ _),SimplexCategory.δ_comp_σ_self,id_comp]
        exact x.property (r.symm ▸ (D : SSet).σ_mem_degenerate j ((D : SSet).δ j.castSucc x.val))
      have e := Fintype.card_le_of_injective _ inj
      simp only [Fintype.card_fin] at e
      change i+2 ≤ n+1 at e
      omega
  exact Finite.of_surjective (fun z : Σ i : Fin (n+1), (D : SSet).nonDegenerate i.val =>
    (⟨_,z.2⟩ : Core (D : SSet))) (fun a => ⟨⟨⟨a.1,Nat.lt_succ_of_le (bound _ a.2)⟩,a.2⟩,rfl⟩)

structure Demand (K : SSet.{u+1}) where
  dim : ℕ
  i : Fin (dim+3)
  left : 0 < i
  right : i < Fin.last (dim+2)
  horn : (Λ[dim+2,i] : SSet) ⟶ K

theorem demands (q : Countable (Cell K)) : Countable (Demand K) := by
  letI each (m : ℕ) (i : Fin (m+3)) :
      Countable ((Λ[m+2,i] : SSet.{u+1}) ⟶ K) := map_count (sub_simplex _) q
  let code (v : Demand K) : Σ m : ℕ, Σ i : Fin (m+3), ((Λ[m+2,i] : SSet.{u+1}) ⟶ K) :=
    ⟨v.dim,v.i,v.horn⟩
  apply Function.Injective.countable (f:=code)
  rintro ⟨m,i,l,r,f⟩ ⟨n,j,w,t,g⟩ e
  obtain ⟨rfl,a⟩ := Sigma.mk.inj e
  obtain ⟨rfl,b⟩ := Sigma.mk.inj (eq_of_heq a)
  obtain rfl := eq_of_heq b
  rfl

def along {f : L ⟶ K} (c : EndCap f) (g : P ⟶ L) : EndCap (g ≫ f) where
  top := c.top
  add x := c.add (g.app _ x)
  head _ := c.head _
  tail _ := c.tail _
  pull θ x := (congrArg (fun y => c.add y) (congrFun (g.naturality θ.op) x)).trans (c.pull _ _)

def inside {f : L ⟶ (B : SSet)} (c : EndCap (f ≫ B.ι))
    (top : c.top ∈ B.obj (op ⦋0⦌))
    (mixed : ∀ m (x : L _⦋m⦌), c.add x ∈ B.obj (op ⦋m+1⦌)) : EndCap f where
  top := ⟨c.top,top⟩
  add x := ⟨c.add x,mixed _ x⟩
  head x := Subtype.ext (c.head x)
  tail x := Subtype.ext (c.tail x)
  pull θ x := Subtype.ext (c.pull θ x)

end GLCFoundations.Neighborhood
