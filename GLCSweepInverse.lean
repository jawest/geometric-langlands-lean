import GLCSweepAssembly
/-! # The other order of the signed involution -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open AlgebraicTopology AlexanderWhitney Preadditive
variable {k : Type u} [Field k] (A : SimplicialObject (ModuleCat.{u} k))

theorem signed_inverse : orient A ≫ undo A = 𝟙 _ := by
  apply (normalization k).map_injective
  rw [CategoryTheory.Functor.map_id]
  ext1 n
  let a := ((normalizedMooreComplex _).map (orient A ≫ undo A)).f n
  change a = 𝟙 _
  have h : project (oppositeModule A) n ≫ a = project (oppositeModule A) n := by
    unfold a
    rw [← project_naturality,NatTrans.comp_app,Category.assoc]
    change (orient A).app (op ⦋n⦌) ≫
      (orient (oppositeModule A)).app (op ⦋n⦌) ≫ project (oppositeModule A) n = _
    rw [orient_project,comp_zsmul]
    have h' : project A n ≫ includeN A n ≫ project (oppositeModule A) n =
        project (oppositeModule A) n := by
      rw [← Category.assoc,project_includeN]
      cases n with
      | zero => erw [DoldKan.PInfty_f_0,Category.id_comp]
      | succ n =>
        have g (i : Fin (n+1)) : A.σ i ≫ project (oppositeModule A) (n+1) = 0 := by
          have e := project_degenerate (oppositeModule A) (Span.turn (SimplexCategory.σ i))
            (fun e => Nat.not_succ_le_self n (SimplexCategory.le_of_mono e))
          change A.map (Span.turn (Span.turn (SimplexCategory.σ i))).op ≫ _ = _ at e
          rw [Span.turn_turn] at e
          exact e
        rw [DoldKan.PInfty_f]
        have e := congrArg (fun f : A _⦋n+1⦌ ⟶ A _⦋n+1⦌ =>
          f ≫ project (oppositeModule A) (n+1)) (DoldKan.P_add_Q_f (X := A) (n+1) (n+1))
        simp only [add_comp,DoldKan.decomposition_Q,sum_comp,Category.assoc,g,comp_zero,
          Finset.sum_const_zero,add_zero,Category.id_comp] at e
        exact e
    have z : (orient A).app (op ⦋n⦌) ≫ project (oppositeModule A) n =
        sign n • project (oppositeModule A) n := by
      rw [← h',← Category.assoc,orient_project,zsmul_comp]
    rw [z,smul_smul,sign_sq,one_smul]
  have e := congrArg (fun f => includeN (oppositeModule A) n ≫ f) h
  simpa only [← Category.assoc,includeN_project,Category.id_comp] using e

end GLCFoundations.FieldStages.Weights.Sweep
