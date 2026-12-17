import GLCOutgoingGraded

/-! # Descent through connective truncation, including cycles at the boundary -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open HomologicalComplex
variable {k : Type u} [Field k]
local notation "M" => Mod k
variable (T : CochainComplex (ModuleCat.{u} k) ℤ)
open Simplicial Opposite CochainComplex.HomComplex TruncatedHom ConnectiveFiber
namespace Outgoing
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ}
variable {J : Type u} [Category.{u} J] {F : J ⥤ CochainComplex (ModuleCat.{u} k) ℤ} {c : Cocone F}

abbrev chains := (mappingBifunctor (A := M) k).flip.obj T ⋙ tr
abbrev maps := chains T ⋙ Abelian.DoldKan.Γ

abbrev entry (A : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℕ) :=
  ((chains T).obj (op A)).X n

abbrev restrictChain (f : A ⟶ B) (n : ℕ) : entry T B n ⟶ entry T A n :=
  ((chains T).map f.op).f n

abbrev raw (A : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℕ)
    (x : entry T A n) : Cochain A T (-(n : ℤ)) :=
  (read (linearHomComplex k A T) n).hom x

theorem restrict_read (f : A ⟶ B) (n : ℕ) (x : entry T B n) :
    raw T A n ((restrictChain T f n).hom x) = pull T f (raw T B n x) :=
  congrArg (fun m => ModuleCat.Hom.hom m x)
    (read_map (precompose (R := k) (G := T) f) n)

theorem closed (x : entry T A 0) : δ 0 1 (raw T A 0 x) = 0 :=
  congrArg (fun m => ModuleCat.Hom.hom m x) (read_closed (linearHomComplex k A T))

theorem lift_zero (z : Cochain A T 0) (hz : δ 0 1 z = 0) :
    ∃ x : entry T A 0, raw T A 0 x = z := by
  let K := linearHomComplex k A T
  let f : ModuleCat.of k k ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ z)
  have hf : f ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (K.d 0 1).hom (r • (z : K.X 0)) = 0
    rw [map_smul,show (K.d 0 1).hom z = 0 from hz,smul_zero]
  let g := K.liftCycles f 1 ((ComplexShape.up ℤ).next_eq' (by decide :
    (ComplexShape.up ℤ).Rel 0 1)) hf
  have hb : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
    ComplexShape.embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
      (by intro i; change -(i : ℤ) ≠ 1; omega)
  let a := K.truncLE'XIsoCycles ComplexShape.embeddingDownNat (i' := 0) rfl hb
  refine ⟨(g ≫ a.inv).hom 1,?_⟩
  change (g ≫ a.inv ≫ a.hom ≫ K.iCycles 0).hom 1 = z
  rw [Iso.inv_hom_id_assoc,liftCycles_i]
  exact LinearMap.toSpanSingleton_one k _ z

theorem chain_glue (h : IsColimit c) (n : ℕ) (z : ∀ j, entry T (F.obj j) n)
    (e : ∀ i j (f : i ⟶ j), (restrictChain T (F.map f) n).hom (z j) = z i) :
    ∃! x : entry T c.pt n, ∀ j, (restrictChain T (c.ι.app j) n).hom x = z j := by
  obtain ⟨b,hb,ub⟩ := graded_glue T h (fun j => raw T (F.obj j) n (z j))
    (fun i j f => by rw [← restrict_read,e])
  have l : ∃ x : entry T c.pt n, raw T c.pt n x = b := by
    cases n with
    | zero =>
      apply lift_zero
      apply glue_closed T h
      intro j
      rw [hb]
      exact closed T (z j)
    | succ n =>
      let a := atSucc (linearHomComplex k c.pt T) n
      refine ⟨a.inv.hom b,?_⟩
      exact congrArg (fun m => ModuleCat.Hom.hom m b) a.inv_hom_id
  obtain ⟨x,hx⟩ := l
  refine ⟨x,fun j => ?_,fun y hy => ?_⟩
  · apply (ModuleCat.mono_iff_injective (read (linearHomComplex k (F.obj j) T) n)).mp inferInstance
    exact (restrict_read T (c.ι.app j) n x).trans ((congrArg (pull T (c.ι.app j)) hx).trans (hb j))
  · apply (ModuleCat.mono_iff_injective (read (linearHomComplex k c.pt T) n)).mp inferInstance
    refine (ub (raw T c.pt n y) ?_).trans hx.symm
    intro j
    exact (restrict_read T (c.ι.app j) n y).symm.trans (congrArg (raw T _ n) (hy j))

end Outgoing
end GLCFoundations.FieldStages
