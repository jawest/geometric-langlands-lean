import GLCWeightComparison

/-! # Reversing twice is exactly the identity, including degenerate summands -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Preadditive AlgebraicTopology AlexanderWhitney SimplicialModule
variable {k : Type u} [Field k] (M : SimplicialObject (ModuleCat.{u} k))

open AlgebraicTopology.DoldKan

theorem other_project (n : ℕ) :
    project (oppositeModule M) n ≫ includeN (oppositeModule M) n ≫ project M n =
      project M n := by
  rw [← Category.assoc,project_includeN]
  cases n with
  | zero => erw [PInfty_f_0,Category.id_comp]
  | succ n =>
    have h (i : Fin (n+1)) : (oppositeModule M).σ i ≫ project M (n+1) = 0 :=
      project_degenerate M (Span.turn (SimplexCategory.σ i))
        (fun e => Nat.not_succ_le_self n (SimplexCategory.le_of_mono e))
    rw [PInfty_f]
    have e := congrArg (fun f : (oppositeModule M) _⦋n+1⦌ ⟶ (oppositeModule M) _⦋n+1⦌ =>
      f ≫ project M (n+1)) (P_add_Q_f (X := oppositeModule M) (n+1) (n+1))
    simp only [add_comp,decomposition_Q,sum_comp,Category.assoc,h,comp_zero,
      Finset.sum_const_zero,add_zero,Category.id_comp] at e
    exact e

theorem orient_project (n : ℕ) :
    (orient M).app (op ⦋n⦌) ≫ project M n = sign n • project M n := by
  rw [project_naturality,orient_normalized]
  change _ ≫ includeN _ n ≫ signed M n ≫ project M n = _
  erw [signed,zsmul_comp,Category.id_comp,comp_zsmul,comp_zsmul,other_project]

theorem sign_sq (n : ℕ) : sign n * sign n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sign,mul_mul_mul_comm,ih,mul_one,← mul_pow,neg_one_mul,neg_neg,one_pow]

def undo : M ⟶ oppositeModule M where
  app t := (orient (oppositeModule M)).app t
  naturality s t θ := by
    have e := (orient (oppositeModule M)).naturality θ
    change M.map (Span.turn (Span.turn (arr θ.unop))).op ≫ _ = _ at e
    rw [Span.turn_turn] at e
    exact e

theorem involution : undo M ≫ orient M = 𝟙 _ := by
  apply (normalization k).map_injective
  rw [CategoryTheory.Functor.map_id]
  ext1 n
  let a := ((normalizedMooreComplex _).map (undo M ≫ orient M)).f n
  change a = 𝟙 _
  have h : project M n ≫ a = project M n := by
    unfold a
    rw [← project_naturality,NatTrans.comp_app,Category.assoc,orient_project,comp_zsmul]
    have z : (undo M).app (op ⦋n⦌) ≫ project M n = sign n • project M n := by
      rw [← other_project M n,← Category.assoc]
      change ((orient (oppositeModule M)).app (op ⦋n⦌) ≫ project (oppositeModule M) n) ≫ _ = _
      rw [orient_project,zsmul_comp]
    rw [z,smul_smul,sign_sq,one_smul]
  have e := congrArg (fun f => includeN M n ≫ f) h
  simpa only [← Category.assoc,includeN_project,Category.id_comp] using e

def opMap {L : SimplicialObject (ModuleCat.{u} k)} (f : M ⟶ L) :
    oppositeModule M ⟶ oppositeModule L where
  app t := f.app t
  naturality _ _ θ := f.naturality (Span.turn (arr θ.unop)).op

theorem undo_map {L : SimplicialObject (ModuleCat.{u} k)} (f : M ⟶ L) :
    f ≫ undo L = undo M ≫ opMap M f := by
  apply (normalization k).map_injective
  ext1 n
  change ((normalizedMooreComplex _).map _).f n = ((normalizedMooreComplex _).map _).f n
  have h : (f ≫ undo L).app (op ⦋n⦌) ≫ project (oppositeModule L) n =
      (undo M ≫ opMap M f).app (op ⦋n⦌) ≫ project (oppositeModule L) n := by
    change (f.app _ ≫ (orient (oppositeModule L)).app _) ≫ _ =
      ((orient (oppositeModule M)).app _ ≫ (opMap M f).app _) ≫ _
    rw [Category.assoc,orient_project,Category.assoc,project_naturality,
      ← Category.assoc,orient_project,zsmul_comp,← project_naturality,comp_zsmul]
    rfl
  rw [project_naturality,project_naturality] at h
  have e := congrArg (fun g => includeN M n ≫ g) h
  simpa only [← Category.assoc,includeN_project,Category.id_comp] using e

end GLCFoundations.FieldStages.Weights
