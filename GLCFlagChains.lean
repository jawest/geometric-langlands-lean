import GLCFlagSection
import GLCPathPrism

/-!
# Normalized integration on free chains

Linearize the actual simplicial set of compatible families. The signed
flag integral commutes with alternating differentials, so restriction
to Moore chains followed by projection gives a normalized chain map.
-/

open CategoryTheory Simplicial Opposite Preadditive AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Right.Integration
open Corner AlexanderWhitney SimplicialModule PathPrism
variable {k : Type u} [Field k] (X : SimplicialObject (ModuleCat.{u} k))
  {Y : SimplicialObject (ModuleCat.{u} k)} {n : ℕ}

abbrev source := free k (flags (underlying X))

private def values {m : ℕ} (z : Family (underlying X) n) : Test.{u} n m (X _⦋m⦌) :=
  fun i a => (z.maps i).app _ a

def evaluate (z : Family (underlying X) n) : X _⦋n⦌ :=
  integral n (values X z)

theorem evaluate_map (f : X ⟶ Y) (z : Family (underlying X) n) :
    (f.app (op ⦋n⦌)).hom (evaluate X z) =
      evaluate Y ((flagsMap (underlyingMap f)).app (op ⦋n⦌) z) :=
  integral_map (f.app (op ⦋n⦌)).hom.toAddMonoidHom (values X z)

private theorem evaluate_face (z : Family (underlying X) (n+1)) (j : Fin (n+2)) :
    (X.δ j).hom (evaluate X z) = integral (n+1) (face j (values X z)) := by
  refine (integral_map (X.δ j).hom.toAddMonoidHom (values X z)).trans ?_
  apply congrArg (integral (n+1))
  funext i a
  exact (congrFun ((z.maps i).naturality (SimplexCategory.δ j).op) a).symm

theorem evaluate_boundary (z : Family (underlying X) (n+1)) :
    ∑ j : Fin (n+2), (-1 : ℤ)^j.val • (X.δ j).hom (evaluate X z) =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val •
        evaluate X ((flags (underlying X)).δ j z) := by
  simp only [evaluate_face]
  have h : Good (values X (m := n) z) := fun i j a b => z.prepend i j _ a b
  exact boundary h

theorem evaluate_embed (x : X _⦋n⦌) :
    (project X n).hom (evaluate X ((embed (underlying X)).app (op ⦋n⦌) x)) =
      (project X n).hom x := by
  let w : (⦋n⦌ ⟶ ⦋n⦌) → (chains X).X n :=
    fun θ => (project X n).hom ((X.map θ.op).hom x)
  have hw (θ : ⦋n⦌ ⟶ ⦋n⦌) (h : θ ≠ 𝟙 _) : w θ = 0 := by
    have hm : ¬ Mono θ := fun _ => h (SimplexCategory.eq_id_of_mono θ)
    change (X.map θ.op ≫ project X n).hom x = _
    rw [project_degenerate _ _ hm, ModuleCat.hom_zero, LinearMap.zero_apply]
  refine (integral_map (project X n).hom.toAddMonoidHom
    (values X ((embed (underlying X)).app (op ⦋n⦌) x))).trans ?_
  refine (integral_cut.{u} w hw).trans ?_
  simp [w]

def degree (n : ℕ) : (source X) _⦋n⦌ ⟶ X _⦋n⦌ :=
  ModuleCat.freeDesc (evaluate X)

theorem degree_apply (z : Family (underlying X) n) :
    (degree X n).hom (ModuleCat.freeMk z) = evaluate X z :=
  ModuleCat.freeDesc_apply (M := X _⦋n⦌) (evaluate X) z

theorem degree_comm (n : ℕ) :
    degree X (n+1) ≫ AlternatingFaceMapComplex.objD X n =
      AlternatingFaceMapComplex.objD (source X) n ≫ degree X n := by
  apply ModuleCat.free_hom_ext
  intro z
  change (degree X (n+1) ≫ AlternatingFaceMapComplex.objD X n).hom (ModuleCat.freeMk z) =
    (AlternatingFaceMapComplex.objD (source X) n ≫ degree X n).hom (ModuleCat.freeMk z)
  simp only [AlternatingFaceMapComplex.objD, comp_sum, sum_comp, comp_zsmul, zsmul_comp,
    ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, degree_apply]
  rw [evaluate_boundary]
  apply Finset.sum_congr rfl
  intro i _
  change _ = _ • (degree X n).hom
    ((ModuleCat.free k).map ((flags (underlying X)).δ i) (ModuleCat.freeMk z))
  rw [ModuleCat.free_map_apply, degree_apply]

/-- The retraction on normalized chains of the free simplicial module. -/
def integrate : chains (source X) ⟶ chains X where
  f n := includeN (source X) n ≫ degree X n ≫ project X n
  comm' i j := by
    rintro (rfl : j + 1 = i)
    rw [Category.assoc, Category.assoc, ← project_d, ← Category.assoc (degree _ _),
      degree_comm, Category.assoc, ← Category.assoc, includeN_d, Category.assoc]

end GLCFoundations.CoherentNerve.Right.Integration
