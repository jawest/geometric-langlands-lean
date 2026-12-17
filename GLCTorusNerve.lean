import GLCTorusDeRham
import GLCTorusFaces
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The cosimplicial algebraic de Rham complex of the torus nerve

Use exterior powers of the Kähler module in every arity and degree.
The invariant exterior algebra has zero differential. The inclusion is
natural, though the projection to weight zero need not be.
-/

open CategoryTheory
open ExteriorAlgebra KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {m n r p q : ℕ}

abbrev InvPiece (n p : ℕ) := ⋀[k]^p (Fin n → k)

def partialD (n p : ℕ) : Piece k n p →ₗ[k] Piece k n (p+1) where
  toFun x := ⟨exteriorD k x.val, exteriorD_degree k x.property⟩
  map_add' _ _ := Subtype.ext (map_add (exteriorD k) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (exteriorD k) _ _)

abbrev terms (n p : ℕ) := ModuleCat.of k (Piece k n p)
abbrev invariants (n p : ℕ) := ModuleCat.of k (InvPiece k n p)

def diff (n p : ℕ) : terms k n p ⟶ terms k n (p+1) := ModuleCat.ofHom (partialD k n p)

theorem diff_sq (n p : ℕ) : diff k n p ≫ diff k n (p+1) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (exteriorD_sq k x.val))

def complex (n : ℕ) : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (terms k n) (diff k n) (diff_sq k n)

def constantComplex (n : ℕ) : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (invariants k n) (fun _ => 0) (by simp)

theorem complex_d (n p : ℕ) : (complex k n).d p (p+1) = diff k n p :=
  CochainComplex.of_d _ _ _ p

def termPull (f : W m →+ W n) (p : ℕ) : Piece k m p →ₗ[k] Piece k n p where
  toFun x := ⟨actualPull k f x.val, actualPull_degree k f x.property⟩
  map_add' _ _ := Subtype.ext (map_add (actualPull k f) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (actualPull k f) _ _)

def constantPull (f : W m →+ W n) (p : ℕ) : InvPiece k m p →ₗ[k] InvPiece k n p where
  toFun x := ⟨wedgePull k f x.val, wedgePull_degree k f x.property⟩
  map_add' _ _ := Subtype.ext (map_add (wedgePull k f) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (wedgePull k f) _ _)

def chainPull (f : W m →+ W n) : complex k m ⟶ complex k n :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun p => ModuleCat.ofHom (termPull k f p))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (exteriorD_pull k f x.val)))

def invariantPull (f : W m →+ W n) : constantComplex k m ⟶ constantComplex k n :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun p => ModuleCat.ofHom (constantPull k f p)) (by simp)

theorem wedgePull_id (v : E k n) : wedgePull k (AddMonoidHom.id _) v = v := by
  rw [wedgePull, cotangent_id, ExteriorAlgebra.map_id]
  rfl

theorem wedgePull_comp (f : W m →+ W n) (g : W n →+ W r) (v : E k m) :
    wedgePull k (g.comp f) v = wedgePull k g (wedgePull k f v) := by
  rw [wedgePull, cotangent_comp, ← map_comp_map]
  rfl

def deRhamNerve : CosimplicialObject (CochainComplex (ModuleCat.{u} k) ℕ) where
  obj a := complex k a.len
  map f := chainPull k (weights f)
  map_id a := by
    rw [weights_id]
    exact HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (actualPull_id k x.val))
  map_comp f g := by
    rw [weights_comp]
    exact HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        Subtype.ext (actualPull_comp k (weights f) (weights g) x.val))

def constantNerve : CosimplicialObject (CochainComplex (ModuleCat.{u} k) ℕ) where
  obj a := constantComplex k a.len
  map f := invariantPull k (weights f)
  map_id a := by
    rw [weights_id]
    exact HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (wedgePull_id k x.val))
  map_comp f g := by
    rw [weights_comp]
    exact HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        Subtype.ext (wedgePull_comp k (weights f) (weights g) x.val))

def includeTerm (n p : ℕ) : InvPiece k n p →ₗ[k] Piece k n p where
  toFun v := ⟨fixed k v.val, fixed_degree k v.property⟩
  map_add' _ _ := Subtype.ext (map_add (fixed k) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (fixed k) _ _)

def includeChain (n : ℕ) : constantComplex k n ⟶ complex k n :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun p => ModuleCat.ofHom (includeTerm k n p)) (by
    intro p
    rw [Limits.zero_comp]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (exteriorD_fixed k x.val)))

theorem actualPull_fixed (f : W m →+ W n) (v : E k m) :
    actualPull k f (fixed k v) = fixed k (wedgePull k f v) := by
  apply Function.LeftInverse.injective (decode_encode k)
  rw [encode_natural, encode_fixed, logPull_single, map_zero, encode_fixed]

theorem include_natural (f : W m →+ W n) :
    invariantPull k f ≫ includeChain k n = includeChain k m ≫ chainPull k f :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (actualPull_fixed k f x.val).symm)

def nerveInclusion : constantNerve k ⟶ deRhamNerve k where
  app a := includeChain k a.len
  naturality _ _ f := include_natural k (weights f)

end
end GLCTorusFrame
