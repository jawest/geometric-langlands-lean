import GLCWindowSample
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
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber
open FieldStages.Outgoing (raw entry closed lift_zero)
local notation "M" => FieldStages.Mod k
variable (h : flat T)

abbrev write (f : X ⟶ Y) {r : ℤ} (x : Cochain A X r) :=
  x.comp (Cochain.ofHom f) (add_zero r)

include h
theorem ext {r : ℤ} {x y : Cochain A (power I T) r}
    (e : ∀ i : I, write (projection h i) x = write (projection h i) y) : x = y := by
  apply Cochain.ext
  intro a b u
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext i
  have p := Cochain.congr_v (e i) a b u
  simp only [write,Cochain.comp_zero_cochain_v,Cochain.ofHom_v] at p
  exact congrArg (fun f => ModuleCat.Hom.hom f v) p

theorem graded {r : ℤ} (x : I → Cochain A T r) :
    ∃ y : Cochain A (power I T) r, ∀ i : I, write (projection h i) y = x i := by
  refine ⟨Cochain.mk (fun a b u =>
    ModuleCat.ofHom (LinearMap.pi (fun i => ((x i).v a b u).hom))),?_⟩
  intro i
  apply Cochain.ext
  intro a b u
  rw [write,Cochain.comp_zero_cochain_v,Cochain.ofHom_v,Cochain.mk_v]
  rfl

abbrev out (A : Ch k) (n : ℕ) (i : I) : entry (power I T) A n ⟶ entry T A n :=
  (tr.map (postcompose (R := k) (F := A) (projection h i))).f n

theorem read_out (i : I) (x : entry (power I T) A n) :
    raw T A n ((out h A n i).hom x) = write (projection h i) (raw (power I T) A n x) :=
  congrArg (fun m => ModuleCat.Hom.hom m x)
    (read_map (postcompose (R := k) (F := A) (projection h i)) n)

theorem chains (x : I → entry T A n) :
    ∃! y : entry (power I T) A n, ∀ i, (out h A n i).hom y = x i := by
  obtain ⟨b,hb⟩ := graded h (fun i => raw T A n (x i))
  have l : ∃ y : entry (power I T) A n, raw (power I T) A n y = b := by
    cases n with
    | zero =>
      apply lift_zero
      apply ext h
      intro i
      rw [write,write,← δ_comp_ofHom,Cochain.zero_comp]
      exact (congrArg (δ 0 1) (hb i)).trans (closed T (x i))
    | succ n =>
      let a := atSucc (linearHomComplex k A (power I T)) n
      exact ⟨a.inv.hom b,congrArg (fun m => ModuleCat.Hom.hom m b) a.inv_hom_id⟩
  obtain ⟨y,hy⟩ := l
  have e (i : I) : (out h A n i).hom y = x i := by
    apply (ModuleCat.mono_iff_injective (TruncatedHom.read (linearHomComplex k A T) n)).mp inferInstance
    exact (read_out h i y).trans ((congrArg (write (projection h i)) hy).trans (hb i))
  refine ⟨y,e,fun z hz => ?_⟩
  apply (ModuleCat.mono_iff_injective (TruncatedHom.read (linearHomComplex k A (power I T)) n)).mp inferInstance
  apply ext h
  intro i
  exact (read_out h i z).symm.trans ((congrArg (raw T A n) ((hz i).trans (e i).symm)).trans
    (read_out h i y))

end GLCFoundations.FilteredField.Windows
