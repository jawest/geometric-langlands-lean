import GLCAffinePullbackCoherence

/-! Direct and iterated canonical pullbacks agree on an affine scalar tower. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffinePullbackCoherence GLCAffinePullbackTower
open GLCAffineTildeFunctor
namespace GLCAffinePullbackTowerPaths
open GLCAffineTildeHomUnique GLCAffineTildeBaseChangeMap GLCAffinePullbackHom
noncomputable section
set_option autoImplicit false
set_option warningAsError true
universe u
set_option maxHeartbeats 350000
set_option maxRecDepth 4096
section Generic
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
variable (P : ModuleCat.{u} R)
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := T)
private theorem top_comp {Z : Scheme.{u}} {M N Q : Z.Modules}
    (a : M ⟶ N) (b : N ⟶ Q) (x : M.val.obj (op ⊤)) :
    topApply (a ≫ b) x = topApply b (topApply a x) := rfl

private theorem top_direct_eval {X Y Z : Scheme.{u}} {f : Y ⟶ Z} {g : X ⟶ Y}
    {k : X ⟶ Z} (e : g ≫ f = k) {M : Z.Modules} {G : X.Modules}
    (d : M ⟶ (push k).obj G) (x : M.val.obj (op ⊤)) (z : G.val.obj (op ⊤))
    (h : topApply d x = z) :
    topApply (d ≫ (pushAlong e).hom.app G) x = z := by
  trans topApply ((pushAlong e).hom.app G) (topApply d x)
  · exact top_comp d ((pushAlong e).hom.app G) x
  trans topApply d x
  · exact pushAlong_top e G (topApply d x)
  · exact h


/-- The transported direct transpose sends global numerators to their scalar extensions. -/
theorem direct_numerator (p : P) :
    topApply (toPush (S := T) P ≫ (pushAlong (specTower (R := R) (S := S) (T := T))).hom.app
      (tilde (MT P))) (numerator P ⊤ p) =
    numerator (MT P) ⊤ ((1 : T) ⊗ₜ[R] p) := by
  let f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S T))
  exact top_direct_eval (f := f) (g := g) (k := kMap)
    (specTower (R := R) (S := S) (T := T)) (M := tilde P) (G := tilde (MT P))
    (toPush (S := T) P) (numerator P ⊤ p)
    (numerator (MT P) ⊤ ((1 : T) ⊗ₜ[R] p)) (toPush_numerator (S := T) P p)

set_option quotPrecheck false
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "MS" => GLCAffineLocalizedBaseChange.Over (S := S)
local notation "q" => cancelTensor (S := S) (T := T) P
local notation "e" => specTower (R := R) (S := S) (T := T)
local notation "L" => (pull g).map (pullToTensor (S := S) P) ≫
        (pullToTensor (S := T) (MS P) ≫ (sheafIso q).hom)
local notation "V" => toPush (S := S) P ≫ (push f).map
        (toPush (S := T) (MS P) ≫ (push g).map (sheafIso q).hom)
local notation "D" => toPush (S := T) P ≫ (pushAlong e).hom.app (tilde (MT P))

/-- The iterated transpose has the same value after tensor cancellation. -/
theorem iterated_numerator (p : P) :
    topApply V (numerator P ⊤ p) = numerator (MT P) ⊤ ((1 : T) ⊗ₜ[R] p) := by
  let y : MS P := (1 : S) ⊗ₜ[R] p
  let z : MT (MS P) := (1 : T) ⊗ₜ[S] y
  trans topApply (sheafIso q).hom (numerator (MT (MS P)) ⊤ z)
  · apply top_iter g f (toPush (S := S) P) (toPush (S := T) (MS P)) (sheafIso q).hom
    · exact toPush_numerator (S := S) P p
    · exact toPush_numerator (S := T) (MS P) y
  · refine (sheafIso_const q ⊤ _ 1 (fun _ _ => Submonoid.one_mem _)).trans ?_
    apply congrArg (numerator (MT P) ⊤)
    dsimp only [y, z]
    rw [cancelTensor_tmul, one_smul]

/-- The two transposes agree by the affine numerator extensionality principle. -/
theorem transposes_equal : V = D := by
  apply hom_ext_of_numerator P
  intro p
  trans numerator (MT P) ⊤ ((1 : T) ⊗ₜ[R] p)
  · exact @iterated_numerator R S T _ _ _ _ _ _ _ P p
  · exact (@direct_numerator R S T _ _ _ _ _ _ _ P p).symm

/-- Canonical sheaf pullbacks along an affine scalar tower compose with cancellation. -/
theorem tower_path : L =
    (GLCAffinePullbackTower.pullAlong e).hom.app (tilde P) ≫ pullToTensor (S := T) P := by
  let adj := (schemeAdj f).comp (schemeAdj g)
  apply (adj.homEquiv (tilde P) (tilde (MT P))).injective
  trans V
  · exact iterated_pull_transpose (S := S) (T := T) P
  trans D
  · exact @transposes_equal R S T _ _ _ _ _ _ _ P
  symm
  trans (schemeAdj kMap).homEquiv (tilde P) (tilde (MT P)) (pullToTensor (S := T) P) ≫
        (pushAlong e).hom.app (tilde (MT P))
  · exact pullAlong_transpose e (pullToTensor (S := T) P)
  · exact congrArg (fun h => h ≫ (pushAlong e).hom.app (tilde (MT P)))
      (pullToTensor_transpose (S := T) P)

end Generic
end
end GLCAffinePullbackTowerPaths
