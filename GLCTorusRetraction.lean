import GLCTorusNerve

/-! # Objectwise equivalence of the two cosimplicial complexes

In characteristic zero the inclusion of invariant exterior powers is
an objectwise homotopy equivalence. Only the forward map is used as
a natural transformation.
-/

open CategoryTheory
open ExteriorAlgebra KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {m n r p q : ℕ}

def projectTerm (n p : ℕ) : Piece k n p →ₗ[k] InvPiece k n p where
  toFun x := ⟨encodeK k x.val 0, encode_degree k x.property 0⟩
  map_add' x y := by
    apply Subtype.ext
    exact congrArg (fun z : Log k n => z 0) (map_add (encodeK k) x.val y.val)
  map_smul' a x := by
    apply Subtype.ext
    exact congrArg (fun z : Log k n => z 0) (map_smul (encodeK k) a x.val)

theorem project_D (x : Actual k n) : encode k (exteriorD k x) 0 = 0 := by
  rw [encode_D]
  exact wedgeD_zero k _

def projectChain (n : ℕ) : complex k n ⟶ constantComplex k n :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun p => ModuleCat.ofHom (projectTerm k n p)) (by
    intro p
    rw [Limits.comp_zero]
    symm
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (project_D k x.val)))

theorem project_fixed (v : E k n) : encode k (fixed k v) 0 = v := by
  rw [encode_fixed, Finsupp.single_eq_same]

theorem include_project (n : ℕ) :
    includeChain k n ≫ projectChain k n = 𝟙 (constantComplex k n) :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (project_fixed k x.val))

def contract : Actual k n →ₗ[k] Actual k n :=
  (decode k).toLinearMap.comp ((show Log k n →ₗ[k] Log k n from homotopy k).comp
    (encodeK k).toLinearMap)

theorem contract_apply (x : Actual k n) :
    contract k x = decode k (homotopy k (encode k x)) := rfl

theorem contract_zero {x : Actual k n} (hx : x ∈ Piece k n 0) : contract k x = 0 := by
  rw [contract_apply, homotopy_zero k (encode_degree k hx), map_zero]

theorem contract_grade {x : Actual k n} (hx : x ∈ Piece k n (p+1)) :
    contract k x ∈ Piece k n p :=
  decode_degree k (homotopy_degree k (encode_degree k hx))

theorem deformation [CharZero k] (x : Actual k n) :
    x = contract k (exteriorD k x) + exteriorD k (contract k x) + fixed k (encode k x 0) := by
  apply Function.LeftInverse.injective (decode_encode k)
  rw [map_add, map_add, encode_fixed, contract_apply, encode_decode, encode_D,
    encode_D, contract_apply, encode_decode]
  symm
  rw [← eq_sub_iff_add_eq]
  exact retract k (encode k x)

def lowerTerm (n p : ℕ) : Piece k n (p+1) →ₗ[k] Piece k n p where
  toFun x := ⟨contract k x.val, contract_grade k x.property⟩
  map_add' _ _ := Subtype.ext (map_add (contract k) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (contract k) _ _)

def lower (n i j : ℕ) : (complex k n).X i ⟶ (complex k n).X j :=
  if h : j + 1 = i then h ▸ (ModuleCat.ofHom (lowerTerm k n j) : terms k n (j+1) ⟶ terms k n j)
  else 0

theorem lower_succ (n p : ℕ) :
    lower k n (p+1) p = ModuleCat.ofHom (lowerTerm k n p) := by
  rw [lower, dif_pos rfl]

def chainDeformation [CharZero k] (n : ℕ) :
    Homotopy (𝟙 (complex k n)) (projectChain k n ≫ includeChain k n) where
  hom := lower k n
  zero i j h := by change ¬j + 1 = i at h; rw [lower, dif_neg h]
  comm i := by
    rw [Homotopy.dNext_cochainComplex, lower_succ, complex_d]
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, add_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have e := deformation k x.val
      rw [contract_zero k x.property, map_zero, add_zero] at e
      exact e
    | succ p =>
      rw [Homotopy.prevD_succ_cochainComplex, lower_succ, complex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (deformation k x.val))

def objectEquiv [CharZero k] (n : ℕ) :
    HomotopyEquiv (constantComplex k n) (complex k n) where
  hom := includeChain k n
  inv := projectChain k n
  homotopyHomInvId := Homotopy.ofEq (include_project k n)
  homotopyInvHomId := (chainDeformation k n).symm

theorem nerve_quasiIso [CharZero k] (a : SimplexCategory) :
    QuasiIso ((nerveInclusion k).app a) :=
  inferInstanceAs (QuasiIso (objectEquiv k a.len).hom)

end
end GLCTorusFrame
