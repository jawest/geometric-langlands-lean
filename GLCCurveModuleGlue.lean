import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Gluing elements and linear maps on a finite principal-open cover

The common target for r and t is the actual localization of the t-module
at powers of r. The maps to it are the canonical localized module maps.
-/

namespace GLCCurveModuleGlue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  {s : Set A} {N : s → Type*} [∀ r, AddCommGroup (N r)] [∀ r, Module A (N r)]
  (f : ∀ r : s, M →ₗ[A] N r) [∀ r, IsLocalizedModule (.powers r.val) (f r)]

def Matches (x : ∀ r, N r) : Prop :=
  ∀ r t : s, IsLocalizedModule.map (.powers r.val) (f r)
    (LocalizedModule.mkLinearMap (.powers r.val) (N t)) (f t) (x r) =
      LocalizedModule.mkLinearMap (.powers r.val) (N t) (x t)

theorem matches_image (m : M) : Matches f (fun r => f r m) := by
  intro r t
  exact IsLocalizedModule.map_apply _ _ _ _ m

theorem matches_sub {x y : ∀ r, N r} (hx : Matches f x) (hy : Matches f y) :
    Matches f (fun r => x r - y r) := by
  intro r t
  rw [map_sub, map_sub, hx r t, hy r t]

variable [Finite s]

/-- A numerator on D(r) becomes a simultaneous numerator on the whole
cover after multiplication by a further power of r. -/
theorem clear (x : ∀ r, N r) (h : Matches f x) (r : s) :
    ∃ (c : Submonoid.powers r.val) (m : M), ∀ t : s, f t m = (c : A) • x t := by
  classical
  letI := Fintype.ofFinite s
  obtain ⟨⟨m,b⟩,hm⟩ := IsLocalizedModule.surj (.powers r.val) (f r) (x r)
  change (b : A) • x r = f r m at hm
  have step (t : s) : ∃ c : Submonoid.powers r.val,
      (c : A) • f t m = (c : A) • ((b : A) • x t) := by
    let g := LocalizedModule.mkLinearMap (.powers r.val) (N t)
    apply (IsLocalizedModule.eq_iff_exists (.powers r.val) g).mp
    rw [← IsLocalizedModule.map_apply (.powers r.val) (f r) g (f t), ← hm,
      map_smul, map_smul, h r t]
  choose c hc using step
  let d := ∏ t, c t
  refine ⟨d * b, (d : A) • m, fun t => ?_⟩
  have hdiv : c t ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  obtain ⟨u,hu⟩ := hdiv
  rw [map_smul, Submonoid.coe_mul, mul_smul, hu, mul_comm (c t), Submonoid.coe_mul,
    mul_smul, mul_smul, hc]

variable (hs : Ideal.span s = ⊤)
include hs

theorem glue (x : ∀ r, N r) (h : Matches f x) : ∃! m : M, ∀ r, f r m = x r := by
  let F := LinearMap.pi f
  let I : Ideal A := (LinearMap.range F).comap (LinearMap.toSpanSingleton A _ x)
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨a,ha,hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs I hn
    obtain ⟨c,m,hm⟩ := clear f x h ⟨a,ha⟩
    exact Set.disjoint_left.mp hd (show c.val ∈ (I : Set A) from ⟨m, funext hm⟩) c.property
  have hmem : x ∈ LinearMap.range F := by
    simpa [I] using I.eq_top_iff_one.mp hI
  obtain ⟨m,hm⟩ := hmem
  exact ⟨m, fun r => congrFun hm r, fun y hy =>
    Module.eq_of_isLocalized_span s hs N f y m (fun r => (hy r).trans (congrFun hm r).symm)⟩

/-- Glue a map from any supplied module, without choosing a basis. -/
theorem glue_hom {P : Type*} [AddCommGroup P] [Module A P]
    (u : ∀ r, P →ₗ[A] N r) (h : ∀ p, Matches f (fun r => u r p)) :
    ∃! v : P →ₗ[A] M, ∀ r, (f r).comp v = u r := by
  choose v hv using fun p => (glue f hs _ (h p)).exists
  let V : P →ₗ[A] M := {
    toFun := v
    map_add' := fun p q => Module.eq_of_isLocalized_span s hs N f _ _ fun r => by
      rw [hv, map_add, map_add, hv, hv]
    map_smul' := fun a p => Module.eq_of_isLocalized_span s hs N f _ _ fun r => by
      rw [hv, map_smul, map_smul, hv, RingHom.id_apply] }
  refine ⟨V, fun r => LinearMap.ext fun p => hv p r, ?_⟩
  intro w hw
  apply LinearMap.ext
  intro p
  exact Module.eq_of_isLocalized_span s hs N f _ _ fun r =>
    (LinearMap.congr_fun (hw r) p).trans (hv p r).symm

end
end GLCCurveModuleGlue
