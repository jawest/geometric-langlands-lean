import GLCLayerUnion
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
open FieldStages.Weights (ambient)
variable {k : Type u} [Field k]

namespace Cells

/-- Any small family of same-dimensional cells whose boundaries already
land in A may be attached at once, using a pushout of apexes. -/
theorem attach (c : Cells A n J) (d : (c.next : SSet) ⟶ ambient k)
    (h : HasColimit (c.old ≫ d)) : HasColimit d := by
  letI := (StableSquare.criterion k).quasi
  apply pushout_colimit c.pushout d (StableSquare.span k) h
  · exact union_colimit _ fun _ => ⟨_,simplex_colimit _⟩
  exact union_colimit _ fun _ => boundary_colimit (StableSquare.span k)
    (StableSquare.criterion k).initial _

theorem attach_in (c : Cells A n J) (d : K ⟶ ambient k)
    (h : HasColimit (A.ι ≫ d)) : HasColimit (c.next.ι ≫ d) :=
  c.attach _ h

theorem contains (c : Cells A n J) (j : J) : c.x j ∈ c.next.obj _ :=
  .inr ⟨j,𝟙 _,by rw [image,op_id,FunctorToTypes.map_id_apply]⟩

theorem nondegenerate (c : Cells A n J) (j : J) : c.x j ∈ K.nonDegenerate n := by
  rintro ⟨m,h,f,y,e⟩
  have b : ¬ Function.Injective f.toOrderHom := by
    intro hf
    have a := Fintype.card_le_of_injective _ hf
    simp only [Fintype.card_fin] at a
    change n+1 ≤ m+1 at a
    omega
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i,g,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f b
    let p := SimplexCategory.σ i ≫ SimplexCategory.δ i.castSucc
    have w : K.map p.op (c.x j) = c.x j := by
      rw [← e,← FunctorToTypes.map_comp_apply,← op_comp]
      unfold p
      rw [Category.assoc,← Category.assoc (SimplexCategory.δ _),
        SimplexCategory.δ_comp_σ_self,Category.id_comp]
    apply c.outside j
    rw [← w]
    apply c.boundary
    rintro s
    obtain ⟨l,hl⟩ := s i.castSucc
    exact Fin.succAbove_ne i.castSucc ((SimplexCategory.σ i).toOrderHom l) hl

end Cells

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
