import GLCWeightDiagram
/-! # Return from the reversed parameter using signed normalized chains -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Preadditive AlgebraicTopology AlexanderWhitney SimplicialModule
variable {k : Type u} [Field k] (M : SimplicialObject (ModuleCat.{u} k))

def oppositeModule : SimplicialObject (ModuleCat.{u} k) where
  obj t := M.obj t
  map θ := M.map (Span.turn (arr θ.unop)).op
  map_id t := by
    change M.map (Span.turn (𝟙 ⦋t.unop.len⦌)).op = _
    rw [Span.turn_id,op_id,CategoryTheory.Functor.map_id]
    rfl
  map_comp {i j l} θ ψ := by
    change M.map (Span.turn (arr ψ.unop ≫ arr θ.unop)).op = _
    rw [Span.turn_comp, op_comp, CategoryTheory.Functor.map_comp]

def sign : ℕ → ℤ
  | 0 => 1
  | n+1 => (-1 : ℤ)^(n+1) * sign n

def signed (n : ℕ) : (oppositeModule M) _⦋n⦌ ⟶ M _⦋n⦌ :=
  sign n • 𝟙 (M _⦋n⦌)

theorem signed_d (n : ℕ) :
    signed M (n+1) ≫ AlternatingFaceMapComplex.objD M n =
      AlternatingFaceMapComplex.objD (oppositeModule M) n ≫ signed M n := by
  unfold AlternatingFaceMapComplex.objD
  rw [comp_sum,sum_comp,← Equiv.sum_comp Fin.revPerm
    (fun i : Fin (n+2) => ((-1 : ℤ)^i.val • (oppositeModule M).δ i) ≫ signed M n)]
  apply Finset.sum_congr rfl
  intro i _
  have h : (oppositeModule M).δ i.rev = M.δ i := by
    change M.map (Span.turn (SimplexCategory.δ i.rev)).op = _
    rw [Reflection.turn_face,Fin.rev_rev]; rfl
  rw [Fin.revPerm_apply,h]
  simp only [signed,zsmul_comp,comp_zsmul,Category.id_comp,Category.comp_id,smul_smul]
  congr 1
  rw [sign, ← mul_assoc,mul_comm ((-1 : ℤ)^i.val),mul_comm (sign n),← pow_add,
    show n + 1 + i.val = i.rev.val + 2 * i.val from by simp only [Fin.val_rev];omega,
    pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

def signedChain : chains (oppositeModule M) ⟶ chains M where
  f n := includeN (oppositeModule M) n ≫ signed M n ≫ project M n
  comm' i j := by
    rintro (rfl : j + 1 = i)
    rw [Category.assoc,Category.assoc,← project_d,← Category.assoc (signed _ _),
      signed_d,Category.assoc,← Category.assoc,includeN_d,Category.assoc]

abbrev normalization (k : Type u) [Field k] :=
  (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).functor

def orient : oppositeModule M ⟶ M := (normalization k).preimage (signedChain M)

theorem orient_normalized :
    (normalizedMooreComplex _).map (orient M) = signedChain M :=
  (normalization k).map_preimage (signedChain M)

end GLCFoundations.FieldStages.Weights
