import GLCFirstJetsSplittings

open TensorProduct KaehlerDifferential
open GLCJet GLCCurveConnectionGlue
namespace GLCJet.Diagonal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
  {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

local notation "J" => Parts k A
local notation "O" => Ω[A⁄k]
local instance : Module A J := Module.compHom J (left k A)

theorem coordinate_map (f : M →ₗ[A] N) (t : J ⊗[A] M) :
    tensorCoordinates k A N (TensorProduct.map LinearMap.id f t) =
      (f (tensorCoordinates k A M t).1, f.lTensor O (tensorCoordinates k A M t).2) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [(TensorProduct.map (LinearMap.id : J →ₗ[A] J) f).map_zero,
      (tensorCoordinates k A N).map_zero, (tensorCoordinates k A M).map_zero]
    change (0 : N × (O ⊗[A] N)) = (f 0, f.lTensor O 0)
    rw [f.map_zero, (f.lTensor O).map_zero]
    rfl
  | tmul z m =>
    obtain ⟨y,rfl⟩ := (splitEquiv k A).surjective z
    have h : tensorCoordinates k A M (splitEquiv k A y ⊗ₜ[A] m) =
        (y.fst • m, y.snd ⊗ₜ[A] m) := tensorCoordinates_tmul k A M y.fst y.snd m
    rw [TensorProduct.map_tmul, LinearMap.id_apply, h]
    have h' : tensorCoordinates k A N (splitEquiv k A y ⊗ₜ[A] f m) =
        (y.fst • f m, y.snd ⊗ₜ[A] f m) := tensorCoordinates_tmul k A N y.fst y.snd (f m)
    rw [h']
    exact Prod.ext (f.map_smul y.fst m).symm (LinearMap.lTensor_tmul _ _ _ _).symm
  | add x y hx hy =>
    rw [(TensorProduct.map (LinearMap.id : J →ₗ[A] J) f).map_add,
      (tensorCoordinates k A N).map_add, (tensorCoordinates k A M).map_add, hx, hy]
    apply Prod.ext
    · exact (f.map_add _ _).symm
    · exact ((f.lTensor O).map_add _ _).symm

def principalMap (f : M →ₗ[A] N) :
    RightPrincipalParts k A M →ₗ[A] RightPrincipalParts k A N where
  toFun t := TensorProduct.map (LinearMap.id : J →ₗ[A] J) f t
  map_add' x y := (TensorProduct.map (LinearMap.id : J →ₗ[A] J) f).map_add x y
  map_smul' a t := by
    apply (jetComparison k A N).injective
    rw [(jetComparison k A N).map_smul]
    change tensorCoordinates k A N (TensorProduct.map LinearMap.id f (a • t)) =
      (show Jet k A N from a • (jetComparison k A N (TensorProduct.map LinearMap.id f t)))
    calc
      _ = mapJet k A f (jetComparison k A M (a • t)) := coordinate_map k A f (a • t)
      _ = a • mapJet k A f (jetComparison k A M t) := by
        rw [(jetComparison k A M).map_smul, (mapJet k A f).map_smul]
      _ = _ := congrArg (fun w : Jet k A N => a • w) (coordinate_map k A f t).symm

theorem comparison_natural (f : M →ₗ[A] N) :
    (jetComparison k A N).toLinearMap.comp (principalMap k A f) =
      (mapJet k A f).comp (jetComparison k A M).toLinearMap := by
  ext t
  exact coordinate_map k A f t

theorem actual_split_comp (C : Connections k A M) :
    (jetComparison k A M).toLinearMap.comp (connectionEquivActualSplittings k A M C).val =
      (splitOfConnection k A M C).val := by
  ext m
  exact (jetComparison k A M).apply_symm_apply ((splitOfConnection k A M C).val m)

/-- A horizontal morphism is exactly a commuting square with the actual
principal-parts splittings and the actual balanced tensor map. -/
theorem actual_horizontal_iff (C : Connections k A M) (H : Connections k A N) (f : M →ₗ[A] N) :
    Horizontal C.val H.val f ↔
      (principalMap k A f).comp (connectionEquivActualSplittings k A M C).val =
        (connectionEquivActualSplittings k A N H).val.comp f := by
  rw [splitting_square_iff k A C H f]
  constructor
  · intro e
    ext m
    apply (jetComparison k A N).injective
    have h := LinearMap.congr_fun e m
    change mapJet k A f ((splitOfConnection k A M C).val m) =
      (splitOfConnection k A N H).val (f m) at h
    change jetComparison k A N (principalMap k A f ((connectionEquivActualSplittings k A M C).val m)) =
      jetComparison k A N ((connectionEquivActualSplittings k A N H).val (f m))
    rw [show jetComparison k A N (principalMap k A f ((connectionEquivActualSplittings k A M C).val m)) =
      mapJet k A f (jetComparison k A M ((connectionEquivActualSplittings k A M C).val m)) from coordinate_map k A f _]
    rw [show jetComparison k A M ((connectionEquivActualSplittings k A M C).val m) =
      (splitOfConnection k A M C).val m from LinearMap.congr_fun (actual_split_comp k A C) m,
      show jetComparison k A N ((connectionEquivActualSplittings k A N H).val (f m)) =
      (splitOfConnection k A N H).val (f m) from LinearMap.congr_fun (actual_split_comp k A H) (f m)]
    exact h
  · intro e
    ext m
    have h := congrArg (jetComparison k A N) (LinearMap.congr_fun e m)
    change jetComparison k A N (principalMap k A f ((connectionEquivActualSplittings k A M C).val m)) =
      jetComparison k A N ((connectionEquivActualSplittings k A N H).val (f m)) at h
    rw [show jetComparison k A N (principalMap k A f ((connectionEquivActualSplittings k A M C).val m)) =
      mapJet k A f (jetComparison k A M ((connectionEquivActualSplittings k A M C).val m)) from coordinate_map k A f _,
      show jetComparison k A M ((connectionEquivActualSplittings k A M C).val m) =
      (splitOfConnection k A M C).val m from LinearMap.congr_fun (actual_split_comp k A C) m,
      show jetComparison k A N ((connectionEquivActualSplittings k A N H).val (f m)) =
      (splitOfConnection k A N H).val (f m) from LinearMap.congr_fun (actual_split_comp k A H) (f m)] at h
    exact h

end
end GLCJet.Diagonal
