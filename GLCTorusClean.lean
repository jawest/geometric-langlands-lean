import GLCTorusMix

/-! # Degeneracies of a product vanish before applying the projector -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

open DoldKan

def expand := along (split (deRhamNerve k)).i
def shrink := along (split (deRhamNerve k)).r

theorem shrink_expand (x : Grid (L k)) : shrink k (expand k x) = x := by
  funext p q
  exact congrArg (fun t : L k ⟶ L k => ((t.f p).f q).hom (x p q)) (split (deRhamNerve k)).ir

theorem expand_degenerate (x : Grid (L k)) (f : ⦋p⦌ ⟶ ⦋r⦌) (hf : ¬ Mono f) (q : ℕ) :
    act k f (expand k x p q).val = 0 := by
  have h := congrArg Quiver.Hom.unop (degeneracy_comp_PInfty (dual (deRhamNerve k)) p f hf)
  rw [unop_comp, unop_zero] at h
  change (project (deRhamNerve k)).f p ≫ (deRhamNerve k).map f = 0 at h
  have e : (split (deRhamNerve k)).i ≫ project (deRhamNerve k) =
      (split (deRhamNerve k)).i := by
    rw [← (split (deRhamNerve k)).ri, ← assoc, (split (deRhamNerve k)).ir, id_comp]
  have a : (split (deRhamNerve k)).i.f p ≫ (deRhamNerve k).map f = 0 := by
    rw [← e, HomologicalComplex.comp_f, assoc, h, comp_zero]
  have b : termPull k (weights f) q (expand k x p q) = 0 :=
    congrArg (fun t => ModuleCat.Hom.hom (HomologicalComplex.Hom.f t q) (x p q)) a
  exact congrArg Subtype.val b

theorem restore (v : Piece k (p+1) q)
    (hv : ∀ i : Fin (p+1), act k (SimplexCategory.σ i) v.val = 0) :
    ((projector (deRhamNerve k) (p+1)).f q).hom v = v := by
  let X := dual (deRhamNerve k)
  let F : (X _⦋p+1⦌ ⟶ X _⦋p+1⦌) →+ ↥(Piece k (p+1) q) :=
    { toFun := fun f => (f.unop.f q).hom v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have z (i : Fin (p+1)) : (((X.σ i).unop).f q).hom v = 0 :=
    Subtype.ext (hv i)
  have u : F ((Q (p+1) (X := X)).f (p+1)) = 0 := by
    rw [decomposition_Q, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [unop_comp, unop_comp, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ModuleCat.comp_apply, ModuleCat.comp_apply, z, map_zero, map_zero]
  have e := congrArg F (P_add_Q_f (X := X) (p+1) (p+1))
  rw [map_add, u, add_zero] at e
  exact e

end
end GLCTorusAW
