import GLCAffineCartierPatchMaps

/-! Bilinear maps of actual module sheaves and their gluing on a cover. -/

open CategoryTheory Opposite AlgebraicGeometry
namespace GLCAffineCartier.Forms
open Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

variable {Z : Scheme.{u}} (T M N : Z.Modules)

abbrev PairAt (U : Z.Opens) := Sec T U →ₗ[Γ(Z, U)] Sec M U →ₗ[Γ(Z, U)] Sec N U

structure Bilinear where
  app : ∀ U, PairAt T M N U
  res : ∀ {U V : Z.Opens} (i : V ⟶ U) (w : Sec T U) (x : Sec M U),
    N.val.map i.op (app U w x) = app V (T.val.map i.op w) (M.val.map i.op x)

namespace Patches
variable {T M N} (P : Patches Z)
  (B : ∀ U, P.small U → PairAt T M N U)
  (h : ∀ {U V : Z.Opens} (i : V ⟶ U) (hu : P.small U) (hv : P.small V) w x,
    N.val.map i.op (B U hu w x) = B V hv (T.val.map i.op w) (M.val.map i.op x))

include h in
private theorem pair_exists (U : Z.Opens) (w : Sec T U) (x : Sec M U) :
    ∃ y : Sec N U, ∀ (V : Z.Opens) (i : V ⟶ U) (hv : P.small V),
      N.val.map i.op y = B V hv (T.val.map i.op w) (M.val.map i.op x) := by
  let V := fun i : P.Index U => i.val
  let ι : ∀ i, V i ⟶ U := fun i => homOfLE i.2.1
  let t := fun i => B (V i) i.2.2 (T.val.map (ι i).op w) (M.val.map (ι i).op x)
  have hc : TopCat.Presheaf.IsCompatible ((SheafOfModules.toSheaf _).obj N).val V t := by
    intro i j
    let a : V i ⊓ V j ⟶ V i := homOfLE inf_le_left
    let b : V i ⊓ V j ⟶ V j := homOfLE inf_le_right
    have hu : P.small (V i ⊓ V j) := P.down inf_le_left i.2.2
    change N.val.map a.op (t i) = N.val.map b.op (t j)
    unfold t
    rw [h a _ hu, h b _ hu, twice, twice, twice, twice]
    rfl
  obtain ⟨y, hy, _⟩ := TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf _).obj N)
    V U ι (P.covers U) t hc
  exact ⟨y, fun W i hw => hy ⟨W, leOfHom i, hw⟩⟩

include h in
theorem glue_bilinear :
    ∃ b : Bilinear T M N, ∀ U (hu : P.small U) w x, b.app U w x = B U hu w x := by
  choose t ht using P.pair_exists B h
  have lin (U : Z.Opens) (w : Sec T U) : ∃ l : Sec M U →ₗ[Γ(Z, U)] Sec N U,
      ∀ x, l x = t U w x := by
    refine ⟨⟨⟨t U w, ?_⟩, ?_⟩, fun _ => rfl⟩
    · intro x y
      apply P.detect (N := N) (U := U)
      intro V i hv
      rw [map_add, ht _ _ _ _ i hv, ht _ _ _ _ i hv, ht _ _ _ _ i hv, map_add, map_add]
    · intro a x
      change t U w (a • x) = a • t U w x
      apply P.detect (N := N) (U := U)
      intro V i hv
      rw [ht _ _ _ _ i hv, M.val.map_smul, N.val.map_smul, ht _ _ _ _ i hv]
      exact (B V hv _).map_smul _ _
  choose l hl using lin
  have bil (U : Z.Opens) : ∃ b : PairAt T M N U, ∀ w x, b w x = t U w x := by
    refine ⟨⟨⟨l U, ?_⟩, ?_⟩, hl U⟩
    · intro w y
      apply LinearMap.ext
      intro x
      change l U (w + y) x = l U w x + l U y x
      rw [hl, hl, hl]
      apply P.detect (N := N) (U := U)
      intro V i hv
      rw [map_add, ht _ _ _ _ i hv, ht _ _ _ _ i hv, ht _ _ _ _ i hv, map_add, map_add]
      rfl
    · intro a w
      apply LinearMap.ext
      intro x
      change l U (a • w) x = a • l U w x
      rw [hl, hl]
      apply P.detect (N := N) (U := U)
      intro V i hv
      rw [ht _ _ _ _ i hv, T.val.map_smul, N.val.map_smul, ht _ _ _ _ i hv]
      exact congrArg (fun l : Sec M V →ₗ[Γ(Z, V)] Sec N V => l (M.val.map i.op x))
        ((B V hv).map_smul (Z.presheaf.map i.op a) (T.val.map i.op w))
  choose b hb using bil
  refine ⟨⟨b, ?_⟩, ?_⟩
  · intro U V i w x
    rw [hb, hb]
    apply P.detect (N := N) (U := V)
    intro W j hw
    rw [twice, ht _ _ _ _ _ hw, ht _ _ _ _ _ hw, twice, twice]
  · intro U hu w x
    have e := ht U w x U (𝟙 U) hu
    rw [show (𝟙 U).op = 𝟙 (op U) from rfl, T.val.map_id, M.val.map_id, N.val.map_id] at e
    exact (hb U w x).trans e

end Patches

variable {T M N}

/-- The tensor property is tested against all module sheaves and all
restriction-compatible bilinear maps on sections. -/
def IsTensor (b : Bilinear T M N) : Prop :=
  ∀ (G : Z.Modules) (c : Bilinear T M G), ∃! u : N ⟶ G,
    ∀ U w x, u.val.app (op U) (b.app U w x) = c.app U w x

theorem tensor_of_frames (P : Patches Z) (b : Bilinear T M N)
    (h : ∀ U, P.small U → ∃ w : Sec T U,
      Function.Bijective (fun a : Γ(Z, U) => a • w) ∧ Function.Bijective (b.app U w)) :
    IsTensor b := by
  intro G c
  have loc (U : Z.Opens) (hu : P.small U) : ∃ l : Sec N U →ₗ[Γ(Z, U)] Sec G U,
      ∀ w x, l (b.app U w x) = c.app U w x := by
    obtain ⟨e, he, hb⟩ := h U hu
    let v := LinearEquiv.ofBijective (b.app U e) hb
    refine ⟨(c.app U e).comp v.symm.toLinearMap, ?_⟩
    intro w x
    obtain ⟨a, rfl⟩ := he.2 w
    dsimp only
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg (fun y => a • c.app U e y) (v.symm_apply_apply x)
  choose L hL using loc
  have nat {U V : Z.Opens} (i : V ⟶ U) (hu : P.small U) (hv : P.small V)
      (x : Sec N U) : G.val.map i.op (L U hu x) = L V hv (N.val.map i.op x) := by
    obtain ⟨e, _, hb⟩ := h U hu
    obtain ⟨y, rfl⟩ := hb.2 x
    rw [hL, c.res, b.res, hL]
  let u := P.morphism L nat
  have hu (U : Z.Opens) (w : Sec T U) (x : Sec M U) :
      u.val.app (op U) (b.app U w x) = c.app U w x := by
    apply P.detect (N := G) (U := U)
    intro V i hv
    rw [← PresheafOfModules.naturality_apply, b.res, c.res]
    exact (P.on_patch L nat V hv _).trans (hL V hv _ _)
  refine ⟨u, hu, ?_⟩
  intro f hf
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.val.app (op U) x = u.val.app (op U) x
  apply P.detect (N := G) (U := U)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  obtain ⟨e, _, hb⟩ := h V hv
  obtain ⟨y, hy⟩ := hb.2 (N.val.map i.op x)
  rw [← hy, hf, hu]

end
end GLCAffineCartier.Forms
