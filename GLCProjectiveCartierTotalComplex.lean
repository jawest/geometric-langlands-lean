import GLCProjectiveCartierTotalRetract

/-! Totalization with the sign δ(ω) − d(f) in degree one. A sheaf map is evaluated on both charts and the intersection. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

abbrev Mid (M N : (Z).Modules) := C₁ k M × C₀ k N
variable {k} {A B M N : (model k).Modules}

def d₀ (d : M ⟶ N) : C₀ k M →ₗ[k] Mid k M N := (δ M).prod (faces d)

def d₁ (d : M ⟶ N) : Mid k M N →ₗ[k] C₁ k N :=
  (δ N).comp (LinearMap.snd _ _ _) - (edge d).comp (LinearMap.fst _ _ _)

theorem d₁_apply (d : M ⟶ N) (x : Mid k M N) :
    d₁ d x = δ N x.2 - edge d x.1 := rfl

def total (d : M ⟶ N) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (d₀ d)) (ModuleCat.ofHom (d₁ d))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact sub_eq_zero.mpr (square d x))

def middle (f : A ⟶ M) (g : B ⟶ N) : Mid k A B →ₗ[k] Mid k M N :=
  (edge f).prodMap (faces g)

def chain {a : A ⟶ B} {d : M ⟶ N} (f : A ⟶ M) (g : B ⟶ N) (w : f ≫ d = a ≫ g) :
    total a ⟶ total d where
  τ₁ := ModuleCat.ofHom (faces f)
  τ₂ := ModuleCat.ofHom (middle f g)
  τ₃ := ModuleCat.ofHom (edge g)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (square f x) (congrArg (fun l => faces l x) w)
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change δ N (faces g x.2) - edge d (edge f x.1) =
      edge g (δ B x.2 - edge a x.1)
    rw [map_sub, square, edge_comp, edge_comp, w]

namespace Retraction
variable {d : M ⟶ N} (t : Retraction A B d)

def includeRows : total (0 : A ⟶ B) ⟶ total d :=
  chain t.i t.j (t.id_zero.trans Limits.zero_comp.symm)
def projectRows : total d ⟶ total (0 : A ⟶ B) :=
  chain t.r t.s (Limits.comp_zero.trans t.ds_zero.symm)

theorem retract : t.includeRows ≫ t.projectRows = 𝟙 _ := by
  ext1
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun l => faces l x) t.ir
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (congrArg (fun l => edge l x.1) t.ir)
      (congrArg (fun l => faces l x.2) t.js)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun l => edge l x) t.js

end Retraction

end
end GLC1.ProjectiveLine.Cartier.Pushed
