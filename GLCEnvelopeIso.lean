import GLCEnvelopeLeast
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}

open FieldStages (leg)
variable (X) (s : Finset (Label X))

abbrev pieces := (coord X).monotone.functor ⋙ diagram X

def assemble : (FieldStages.diagram (F X)).obj s ⟶ obj (coord X s) :=
  Sigma.desc (fun j : s => incl (sub j.property))

theorem component (j : s) :
    leg (F X) s j ≫ assemble X s = incl (sub j.property) := Sigma.ι_desc _ _

def readback : obj (coord X s) ⟶ (FieldStages.diagram (F X)).obj s :=
  inc (coord X s) ≫ ∑ j : s, pick j.val ≫ leg (F X) s j

theorem assemble_readback : assemble X s ≫ readback X s = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  change leg (F X) s i ≫ _ = leg (F X) s i ≫ _
  rw [← assoc,component,readback,← assoc,incl_inc,Preadditive.comp_sum,comp_id]
  rw [Finset.sum_eq_single i]
  · rw [← assoc,diagonal,id_comp]
  · intro j _ h
    rw [← assoc,off (show i.val ≠ j.val from fun e => h (Subtype.ext e.symm)),zero_comp]
  exact fun h => (h (Finset.mem_univ _)).elim

theorem onto_component (i : ℤ) : Function.Surjective ((assemble X s).f i).hom := by
  let g := assemble X s ≫ inc (coord X s)
  let T := fun j => LinearMap.range (g.f j).hom
  have l : ∀ j m, ∀ x ∈ T j, (X.d j m).hom x ∈ T m := by
    rintro j m _ ⟨x,rfl⟩
    refine ⟨(((FieldStages.diagram (F X)).obj s).d j m).hom x,?_⟩
    exact congrArg (fun f => ModuleCat.Hom.hom f x) (g.comm j m).symm
  have w (a : Label X) (h : a ∈ s) :
      (vector a).2 ∈ T (vector a).1 := by
    let j : s := ⟨a,h⟩
    let y : (F X a).X (vector a).1 := ⟨_,member a⟩
    refine ⟨((leg (F X) s j).f _).hom y,?_⟩
    change ((leg (F X) s j ≫ assemble X s ≫ inc _).f _).hom y = _
    rw [← assoc,component,incl_inc]
    rfl
  intro y
  obtain ⟨z,hz⟩ := on_coord (𝟙 X) T l w i y.val y.property
  exact ⟨z,Subtype.ext hz⟩

theorem readback_assemble : readback X s ≫ assemble X s = 𝟙 _ := by
  have h : assemble X s ≫ readback X s ≫ assemble X s = assemble X s ≫ 𝟙 _ := by
    rw [← assoc,assemble_readback,id_comp,comp_id]
  ext1 i
  letI : Epi ((assemble X s).f i) := (ModuleCat.epi_iff_surjective _).mpr (onto_component X s i)
  exact (cancel_epi ((assemble X s).f i)).mp (congrArg (fun f => Hom.f f i) h)

def compare : FieldStages.diagram (F X) ≅ pieces X :=
  NatIso.ofComponents (fun t => ⟨assemble X t,readback X t,assemble_readback X t,readback_assemble X t⟩)
    (by
      intro a b f
      apply Sigma.hom_ext
      intro j
      change leg (F X) a j ≫ (FieldStages.diagram (F X)).map f ≫ assemble X b =
        leg (F X) a j ≫ assemble X a ≫ incl ((coord X).monotone (leOfHom f))
      rw [← assoc,FieldStages.transition,component,← assoc,component]
      apply (cancel_mono (inc (coord X b))).mp
      rw [incl_inc,assoc,incl_inc,incl_inc])

end GLCFoundations.FiniteSubcomplex.Envelope
