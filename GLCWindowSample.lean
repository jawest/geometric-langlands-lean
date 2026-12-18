import GLCFilteredTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}

open Filter
variable [SemilatticeSup I] [Nonempty I]

/-- Functions vanishing above some finite bound. -/
def transient (I : Type u) [SemilatticeSup I] (V : ModuleCat.{u} k) :
    Submodule k (I → V) where
  carrier := {x | ∀ᶠ i in atTop, x i = 0}
  zero_mem' := Eventually.of_forall (fun _ => rfl)
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i h => by
      change x i + y i = 0
      rw [h.1,h.2,add_zero]
  smul_mem' := by
    intro a x hx
    exact Eventually.mono hx fun i h => by
      change a • x i = 0
      rw [h,smul_zero]

/-- Constants embed in the quotient by eventually zero functions.
Choose a linear retraction there. No topology or convergence on the
field is needed, and there is no naturality claim in the output space. -/
theorem retraction (I : Type u) [SemilatticeSup I] [Nonempty I] (V : ModuleCat.{u} k) :
    ∃ r : (I → V) →ₗ[k] V, ∀ (x : I → V) (v : V), (∀ᶠ i in atTop, x i = v) → r x = v := by
  let N := transient I V
  let j : V →ₗ[k] ((I → V) ⧸ N) := N.mkQ.comp (LinearMap.pi fun _ => LinearMap.id)
  have hj : Function.Injective j := by
    intro a b h
    have e : (fun _ : I => a) - (fun _ => b) ∈ N :=
      (Submodule.Quotient.eq N).mp h
    obtain ⟨i,t⟩ := (show ∀ᶠ _ : I in atTop, a - b = 0 from e).exists
    exact sub_eq_zero.mp t
  obtain ⟨l,h⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨l.comp N.mkQ,fun x v e => ?_⟩
  have q : N.mkQ x = j v := (Submodule.Quotient.eq N).mpr
    (show ∀ᶠ i in atTop, x i - v = 0 from e.mono fun _ a => sub_eq_zero.mpr a)
  change l (N.mkQ x) = v
  rw [q]
  exact DFunLike.congr_fun h v

abbrev flat (T : Ch k) := FieldStages.Flat T

def power (I : Type u) (T : Ch k) : Ch k :=
  zeroDifferentialComplex (fun i => ModuleCat.of k (I → T.X i))

def projection (h : flat T) (i : I) : power I T ⟶ T where
  f _ := ModuleCat.ofHom (LinearMap.proj i)
  comm' a b _ := by rw [h a b,comp_zero];simp [power,zeroDifferentialComplex]

def sample (I : Type u) [SemilatticeSup I] [Nonempty I] (h : flat T) : power I T ⟶ T where
  f n := ModuleCat.ofHom (retraction I (T.X n)).choose
  comm' a b _ := by rw [h a b,comp_zero];simp [power,zeroDifferentialComplex]

def diagonal (I : Type u) (h : flat T) : T ⟶ power I T where
  f _ := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id)
  comm' a b _ := by rw [h a b,zero_comp];simp [power,zeroDifferentialComplex]

def mask (i : I) (T : Ch k) : power I T ⟶ power I T where
  f _ := ModuleCat.ofHom (LinearMap.pi fun j => LinearMap.proj (i ⊔ j))
  comm' _ _ _ := by simp [power,zeroDifferentialComplex]


theorem mask_sample (h : flat T) (i : I) : mask i T ≫ sample I h = sample I h := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := ((mask i T).f n).hom x
  let r := (retraction I (T.X n)).choose
  change r y = r x
  rw [← sub_eq_zero,← map_sub]
  apply (retraction I (T.X n)).choose_spec
  filter_upwards [eventually_ge_atTop i] with j hj
  change x (i ⊔ j) - x j = 0
  rw [sup_eq_right.mpr hj,sub_self]

theorem diag_sample (I : Type u) [SemilatticeSup I] [Nonempty I] (h : flat T) :
    diagonal I h ≫ sample I h = 𝟙 _ := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (retraction I (T.X n)).choose_spec (fun _ => x) x (Eventually.of_forall fun _ => rfl)

omit [Nonempty I] in
theorem mask_proj (h : flat T) (i j : I) :
    mask i T ≫ projection h j = projection h (i ⊔ j) := by
  ext1 n
  rfl

end GLCFoundations.FilteredField.Windows
