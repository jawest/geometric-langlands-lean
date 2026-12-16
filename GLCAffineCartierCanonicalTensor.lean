import GLCAffineCartierSignedCharts

/-! Transport the universal derivation and tensor property to the signed twist. -/

open CategoryTheory Opposite AlgebraicGeometry
namespace GLCAffineCartier.Signed
open Forms Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

section
variable {Z : Scheme.{u}} {S T M N : Z.Modules}

def precompose (f : S ⟶ T) (b : Bilinear T M N) : Bilinear S M N where
  app U := (b.app U).comp (show Sec S U →ₗ[Γ(Z, U)] Sec T U from (f.val.app (op U)).hom)
  res := by
    intro U V i w x
    change N.val.map i.op (b.app U (f.val.app (op U) w) x) = _
    rw [b.res, ← PresheafOfModules.naturality_apply]
    rfl

theorem tensor_iso (e : S ≅ T) (b : Bilinear T M N) (h : IsTensor b) :
    IsTensor (precompose e.hom b) := by
  intro G c
  obtain ⟨f, hf, uniq⟩ := h G (precompose e.inv c)
  refine ⟨f, ?_, ?_⟩
  · intro U w x
    exact (hf U (e.hom.val.app (op U) w) x).trans
      (congrArg (fun z => c.app U z x) (iso_cancel e U w))
  · intro g hg
    apply uniq
    intro U w x
    have hx := hg U (e.inv.val.app (op U) w) x
    change g.val.app (op U) (b.app U (e.hom.val.app (op U)
      (e.inv.val.app (op U) w)) x) = _ at hx
    rw [show e.hom.val.app (op U) (e.inv.val.app (op U) w) = w from
      iso_cancel e.symm U w] at hx
    exact hx

end

open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
open TwoChart (Connections)
open Geometry (sheaf)

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "Z" => model k

def transportD {M N : (model k).Modules} (f : M ⟶ N) (d : Relative k M) : Relative k N where
  app U := (f.val.app (op U)).hom.toAddMonoidHom.comp (d.app U)
  res := by
    intro U V i x
    change f.val.app (op V) (d.app V _) = N.val.map i.op (f.val.app (op U) _)
    rw [d.res, PresheafOfModules.naturality_apply]
  mul U x y := by
    change f.val.app (op U) (d.app U (x * y)) = _
    rw [d.mul, map_add, map_smul, map_smul]
    rfl
  constant s U hu x c h := by
    change f.val.app (op U) (d.app U x) = 0
    rw [d.constant s U hu x c h, map_zero]

def signedD (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    Relative k (canonical k) :=
  transportD (canonicalIso k).inv (universalD k p)

private theorem transport_app {M N A : (model k).Modules} (e : M ≅ N)
    (m : M ⟶ A) (n : N ⟶ A) (h : e.hom ≫ n = m) (d : Relative k N)
    (U : (Z).Opens) (a : Γ(Z, U)) :
    m.val.app (op U) ((transportD e.inv d).app U a) = n.val.app (op U) (d.app U a) := by
  have h' : e.inv ≫ m = n := (Iso.inv_comp_eq e).mpr h.symm
  exact congrArg (fun f : N ⟶ A => f.val.app (op U) (d.app U a)) h'

theorem signed_zero (U : (Z).Opens) (a : Γ(Z, U)) :
    (first k).val.app (op U) ((signedD k p).app U a) =
      derive (scalar k p) (chartMap k Side.zero ⁻¹ᵁ U) ((chartMap k Side.zero).app U a) := by
  exact (transport_app (canonicalIso k) (first k) (projection k Side.zero)
    (first_projection k) (universalD k p) U a).trans (coefficient k p Side.zero U a)

theorem signed_infinity (U : (Z).Opens) (a : Γ(Z, U)) :
    (second k).val.app (op U) ((signedD k p).app U a) =
      -derive (scalar k p) (chartMap k Side.infinity ⁻¹ᵁ U) ((chartMap k Side.infinity).app U a) := by
  have h : (canonicalIso k).hom ≫ projection k Side.infinity = -second k := by
    change comparison k ≫ _ = _
    rw [second_projection, show (-frame k).hom = -(frame k).hom from rfl, push_neg,
      Preadditive.comp_neg]
    rfl
  exact neg_eq_iff_eq_neg.mp ((transport_app (canonicalIso k) (-second k)
    (projection k Side.infinity) h (universalD k p) U a).trans
      (coefficient k p Side.infinity U a))

theorem infinity_coordinate (U : (Z).Opens) (hu : U ≤ (chartMap k Side.infinity).opensRange) :
    (second k).val.app (op U) ((signedD k p).app U (parameter Side.infinity U hu Polynomial.X)) =
      -(1 : Γ(line k, chartMap k Side.infinity ⁻¹ᵁ U)) := by
  rw [signed_infinity, parameter_chart]
  have h := derive_toOpen (scalar k p) (chartMap k Side.infinity ⁻¹ᵁ U) Polynomial.X
  rw [show (scalar k p).op Polynomial.X = 1 from Polynomial.derivative_X, map_one] at h
  exact congrArg Neg.neg h

theorem signed_universal {N : (model k).Modules} (δ : Relative k N) :
    ∃! u : canonical k ⟶ N, ∀ U a,
      u.val.app (op U) ((signedD k p).app U a) = δ.app U a := by
  obtain ⟨f, hf, he⟩ := universal p δ
  let e := canonicalIso k
  refine ⟨e.hom ≫ f, ?_, ?_⟩
  · intro U a
    exact (congrArg (f.val.app (op U)) (iso_cancel e.symm U ((universalD k p).app U a))).trans
      (hf U a)
  · intro g hg
    have ht : e.inv ≫ g = f := he _ hg
    rw [← ht, e.hom_inv_id_assoc]

theorem signed_generator (U : (Z).Opens) (hu : (atlas k).small U) (w : Sec (canonical k) U) :
    ∃ a f : Γ(Z, U), a • (signedD k p).app U f = w := by
  let e := canonicalIso k
  obtain ⟨a, f, h⟩ := generator p U hu (e.hom.val.app (op U) w)
  refine ⟨a, f, ?_⟩
  have h' := (congrArg (e.inv.val.app (op U)) h).trans (iso_cancel e U w)
  rw [map_smul] at h'
  exact h'

section
variable {p : ℕ} [CharP k p] [NeZero p] (P : Connections k p)
local notation "M" => sheaf (forgetPair P)

theorem canonical_tensor :
    ∃ b : Bilinear (canonical k) M (forms P), IsTensor b ∧
      ∀ U a x, nabla P U (a • x) = b.app U ((signedD k p).app U a) x + a • nabla P U x := by
  obtain ⟨b, hb, h⟩ := tensor_target P
  let e := canonicalIso k
  refine ⟨precompose e.hom b, tensor_iso e b hb, ?_⟩
  intro U a x
  rw [h]
  exact congrArg (fun w => b.app U w x + a • nabla P U x)
    (iso_cancel e.symm U ((universalD k p).app U a)).symm

end
end
end GLCAffineCartier.Signed
