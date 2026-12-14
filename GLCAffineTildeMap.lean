import GLCAffineLineStalk

/-! Maps of the actual Mathlib tilde presheaves of base-ring modules. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
namespace GLCAffineTildeMap
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
set_option warningAsError true
set_option maxHeartbeats 1000000

def atPoint (f : M →ₗ[R] N) (p : PrimeSpectrum.Top R) :
    Tilde.Localizations M p →ₗ[R] Tilde.Localizations N p :=
  IsLocalizedModule.map p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl N) f

private theorem atPoint_numerator (f : M →ₗ[R] N) (p : PrimeSpectrum.Top R) (m : M) :
    atPoint f p (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m) =
      LocalizedModule.mkLinearMap p.asIdeal.primeCompl N (f m) :=
  IsLocalizedModule.map_apply _ _ _ _ _

/-- Apply the module map to the numerator and keep the denominator in each local chart. -/
def onSections (f : M →ₗ[R] N) (U : Opens (PrimeSpectrum.Top R)) :
    (tildeInModuleCat M).obj (op U) →ₗ[R] (tildeInModuleCat N).obj (op U) where
  toFun s :=
    ⟨fun p => atPoint f p.1 (s.1 p), fun y => by
      obtain ⟨V, hy, i, m, d, h⟩ := s.2 y
      refine ⟨V, hy, i, f m, d, fun p => ⟨(h p).1, ?_⟩⟩
      change d • atPoint f p.1 (s.1 (i p)) =
        LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl N (f m)
      rw [← map_smul, (h p).2, atPoint_numerator]⟩
  map_add' s t := Subtype.eq (funext fun p => (atPoint f p.1).map_add (s.1 p) (t.1 p))
  map_smul' a s := Subtype.eq (funext fun p => (atPoint f p.1).map_smul a (s.1 p))

@[simp] theorem onSections_apply (f : M →ₗ[R] N) (U : Opens (PrimeSpectrum.Top R))
    (s : (tildeInModuleCat M).obj (op U)) (p : U) :
    (onSections f U s).1 p = atPoint f p.1 (s.1 p) := rfl

theorem onSections_res (f : M →ₗ[R] N) (U V : Opens (PrimeSpectrum.Top R)) (i : V ⟶ U)
    (s : (tildeInModuleCat M).obj (op U)) :
    onSections f V ((tildeInModuleCat M).map i.op s) =
      (tildeInModuleCat N).map i.op (onSections f U s) :=
  Subtype.eq (funext fun _ => rfl)

/-- The sectionwise maps assemble into a morphism of the actual presheaves. -/
def tildeMap (f : M →ₗ[R] N) : tildeInModuleCat M ⟶ tildeInModuleCat N where
  app U := ModuleCat.ofHom (X := (tildeInModuleCat M).obj U)
    (Y := (tildeInModuleCat N).obj U) (onSections f U.unop)
  naturality U V i := by
    ext s
    exact onSections_res f U.unop V.unop i.unop s

theorem onSections_toOpen (f : M →ₗ[R] N) (U : Opens (PrimeSpectrum.Top R)) (m : M) :
    onSections f U (Tilde.toOpen M U m) = Tilde.toOpen N U (f m) :=
  Subtype.eq (funext fun p => atPoint_numerator f p.1 m)

theorem onSections_const (f : M →ₗ[R] N) (U : Opens (PrimeSpectrum.Top R)) (m : M)
    (d : R) (h : ∀ x ∈ U, d ∈ (x : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    onSections f U (Tilde.const M m d U h) = Tilde.const N (f m) d U h := by
  apply Subtype.eq
  funext p
  change atPoint f p.1 (LocalizedModule.mk m ⟨d, h p.1 p.2⟩) =
    LocalizedModule.mk (f m) ⟨d, h p.1 p.2⟩
  simpa only [← IsLocalizedModule.mk_eq_mk'] using
    (IsLocalizedModule.map_mk' p.1.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl N) f m ⟨d, h p.1 p.2⟩)

/-- On germs the presheaf map is the usual localization of the module map. -/
theorem tildeMap_germ (f : M →ₗ[R] N) (U : Opens (PrimeSpectrum.Top R))
    (x : PrimeSpectrum.Top R) (hx : x ∈ U) (s : (tildeInModuleCat M).obj (op U)) :
    Tilde.stalkToFiberLinearMap N x
        ((TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map (tildeMap f)
          ((tildeInModuleCat M).germ U x hx s)) =
      atPoint f x (Tilde.stalkToFiberLinearMap M x ((tildeInModuleCat M).germ U x hx s)) := by
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, Tilde.stalkToFiberLinearMap_germ,
    Tilde.stalkToFiberLinearMap_germ]
  rfl

end
end GLCAffineTildeMap
