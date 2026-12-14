import GLCAffineTildeFromGlobal

/-! The natural affine mapping property (Stacks Project, Tag 01I7). -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeLocalQuotient GLCAffineTildeFromGlobal GLCAffineTildeHomUnique
namespace GLCAffineTildeHomEquiv
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
variable {G H : (Spec (CommRingCat.of R)).Modules}
local notation "O" => Opens (PrimeSpectrum.Top R)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 420000

/-- The canonical module map taking a numerator to its actual global section. -/
def numeratorMap (M : ModuleCat.{u} R) : M ⟶ Global (tilde M) :=
  ModuleCat.semilinearMapAddEquiv (globalRingMap R) M ((tilde M).val.obj (op (⊤ : O)))
    { toFun := numerator M ⊤
      map_add' := fun m n => by
        apply Subtype.eq
        funext p
        exact (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl M).map_add m n
      map_smul' := fun r m => by
        apply Subtype.eq
        funext p
        change LocalizedModule.mk (r • m) (1 : p.1.asIdeal.primeCompl) =
          (algebraMap R (Localization.AtPrime p.1.asIdeal) r) •
            LocalizedModule.mk m (1 : p.1.asIdeal.primeCompl)
        rw [algebraMap_smul, LocalizedModule.smul'_mk] }

/-- The section map at the whole affine, with scalars restricted along constant sections. -/
def globalMap (f : G ⟶ H) : Global G ⟶ Global H :=
  (ModuleCat.restrictScalars (globalRingMap R)).map (f.val.app (op (⊤ : O)))

/-- Evaluate a sheaf morphism on the global numerators. -/
def evaluate (f : tilde M ⟶ G) : M ⟶ Global G :=
  numeratorMap M ≫ globalMap f

theorem evaluate_apply (f : tilde M ⟶ G) (m : M) :
    evaluate f m = f.val.app (op (⊤ : O)) (numerator M ⊤ m) := rfl

/-- The affine mapping property for any target module sheaf. -/
def homEquiv (M : ModuleCat.{u} R) (G : (Spec (CommRingCat.of R)).Modules) :
    (tilde M ⟶ G) ≃ (M ⟶ Global G) where
  toFun := evaluate
  invFun := fromGlobal
  left_inv f := by
    apply hom_ext_of_numerator M
    intro m
    exact fromGlobal_numerator (G := G) (evaluate f) m
  right_inv a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact fromGlobal_numerator (G := G) a m

/-- Naturality in the target, with its actual global-section map. -/
theorem homEquiv_naturality (f : tilde M ⟶ G) (g : G ⟶ H) :
    homEquiv M H (f ≫ g) = homEquiv M G f ≫ globalMap g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl

theorem homEquiv_apply (f : tilde M ⟶ G) (m : M) :
    homEquiv M G f m = f.val.app (op (⊤ : O)) (numerator M ⊤ m) := rfl

/-- Naturality in the source, along the actual associated-module sheaf functor. -/
theorem homEquiv_naturality_source {L : ModuleCat.{u} R} (b : L ⟶ M) (f : tilde M ⟶ G) :
    homEquiv L G ((GLCAffineTildeFunctor.tildeFunctor R).map b ≫ f) =
      b ≫ homEquiv M G f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change f.val.app (op (⊤ : O))
      (((GLCAffineTildeFunctor.tildeFunctor R).map b).val.app (op (⊤ : O))
        (numerator L ⊤ m)) =
    f.val.app (op (⊤ : O)) (numerator M ⊤ (b m))
  apply congrArg (fun x => f.val.app (op (⊤ : O)) x)
  exact GLCAffineTildeMap.onSections_const b.hom ⊤ m 1 (fun _ _ => Submonoid.one_mem _)

end
end GLCAffineTildeHomEquiv
