import GLCProjectiveLineDeRhamGroups

/-! The actual two-open Čech row of a module sheaf, over the base field. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 95000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

abbrev chart (i : Side.{u}) := (chartMap k i).opensRange
abbrev meet := chart k Side.zero ⊓ chart k Side.infinity
abbrev S (M : (Z).Modules) (U : (Z).Opens) := ↑(M.val.obj (op U))
def scalars (U : (Z).Opens) : k →+* (Z).ringCatSheaf.val.obj (op U) :=
  ((Z).ringCatSheaf.val.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp
    (Sections.baseScalars k)
scoped instance moduleS (M : (Z).Modules) (U : (Z).Opens) : Module k (S k M U) :=
  Module.compHom (S k M U) (scalars k U)

variable {k} {M N L : (model k).Modules} {U V : (model k).Opens}

def res (M : (Z).Modules) (e : V ≤ U) : S k M U →ₗ[k] S k M V where
  toFun := M.val.map (homOfLE e).op
  map_add' x y := by apply map_add
  map_smul' a x := by
    have h : (Z).ringCatSheaf.val.map (homOfLE e).op (scalars k U a) = scalars k V a := by
      let t := (homOfLE (show U ≤ ⊤ from le_top)).op
      change ((Z).ringCatSheaf.val.map t ≫ (Z).ringCatSheaf.val.map (homOfLE e).op)
        (Sections.baseScalars k a) = _
      rw [← Functor.map_comp]
      rfl
    exact (M.val.map_smul (homOfLE e).op (scalars k U a) x).trans
      (congrArg (· • M.val.map (homOfLE e).op x) h)

private def narrow {R : Type u} [Ring R] {A B : ModuleCat.{u} R} (φ : k →+* R) (g : A ⟶ B) :
    letI := Module.compHom A φ
    letI := Module.compHom B φ
    A →ₗ[k] B :=
  letI := Module.compHom A φ
  letI := Module.compHom B φ
  { toFun := g, map_add' := fun x y => map_add g.hom x y,
    map_smul' := fun a x => g.hom.map_smul (φ a) x }

def act (f : M ⟶ N) (U : (Z).Opens) : S k M U →ₗ[k] S k N U :=
  narrow (scalars k U) (f.val.app (op U))

theorem natural (f : M ⟶ N) (e : V ≤ U) (x : S k M U) :
    act f V (res M e x) = res N e (act f U x) :=
  PresheafOfModules.naturality_apply f.val _ x

variable (k)
abbrev C₀ (M : (Z).Modules) := S k M (chart k Side.zero) × S k M (chart k Side.infinity)
abbrev C₁ (M : (Z).Modules) := S k M (meet k)
variable {k}

def δ (M : (Z).Modules) : C₀ k M →ₗ[k] C₁ k M :=
  (res M inf_le_left).comp (LinearMap.fst _ _ _) -
    (res M inf_le_right).comp (LinearMap.snd _ _ _)

def faces (f : M ⟶ N) : C₀ k M →ₗ[k] C₀ k N :=
  (act f _).prodMap (act f _)

abbrev edge (f : M ⟶ N) := act f (meet k)

theorem square (f : M ⟶ N) (x : C₀ k M) : δ N (faces f x) = edge f (δ M x) := by
  change _ = act f _ (res M inf_le_left x.1 - res M inf_le_right x.2)
  rw [map_sub, natural, natural]
  rfl

theorem faces_comp (f : M ⟶ N) (g : N ⟶ L) (x : C₀ k M) :
    faces g (faces f x) = faces (f ≫ g) x := rfl

theorem edge_comp (f : M ⟶ N) (g : N ⟶ L) (x : C₁ k M) :
    edge g (edge f x) = edge (f ≫ g) x := rfl

end
end GLC1.ProjectiveLine.Cartier.Pushed
