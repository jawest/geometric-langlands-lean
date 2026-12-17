import GLCSupportIntersection
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.FiniteSupport
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y A B : Ch k} {J : Type u}
open CochainComplex.HomComplex TruncatedHom ConnectiveFiber SimplicialModule
variable (F : J → Ch k)

variable (A : Ch k) (b : Finset J)

def below : {s : Finset J // s < b} ⥤ Finset J where
  obj s := s.val
  map f := homOfLE (leOfHom f)

abbrev lower := below b ⋙ diagram F ⋙ functor A

def lowerCone : Cocone (lower F A b) where
  pt := atStage F A b
  ι := {
    app s := up F A s.property.le
    naturality := by
      intro s t h
      let D := diagram F ⋙ functor A
      change D.map ((below b).map h) ≫ D.map (homOfLE t.property.le) =
        D.map (homOfLE s.property.le) ≫ 𝟙 _
      rw [← D.map_comp,comp_id]
      rfl }

abbrev latch := colimit (lower F A b)
abbrev insertAt (s : {s : Finset J // s < b}) :
    atStage F A s.val ⟶ latch F A b := colimit.ι (lower F A b) s
abbrev attach : latch F A b ⟶ atStage F A b := colimit.desc _ (lowerCone F A b)

theorem insert_attach (s : {s : Finset J // s < b}) :
    insertAt F A b s ≫ attach F A b = up F A s.property.le :=
  colimit.ι_desc (lowerCone F A b) s

theorem down {s t : {s : Finset J // s < b}} (h : s.val ≤ t.val) :
    up F A h ≫ insertAt F A b t = insertAt F A b s :=
  colimit.w (lower F A b) (homOfLE (show s ≤ t from h))

/-- The full latching map (all proper subsets, including incomparable
ones) is a monomorphism. No restriction on A or the cardinality of J. -/
theorem attach_mono : Mono (attach F A b) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro i
  apply (mono_iff_injective _).mpr
  intro x y h
  let c := isColimitOfPreserves ((evaluation _ _).obj i) (colimit.isColimit (lower F A b))
  obtain ⟨s,u,r⟩ := Types.jointly_surjective_of_isColimit c x
  obtain ⟨t,v,q⟩ := Types.jointly_surjective_of_isColimit c y
  change (insertAt F A b s).app i u = x at r
  change (insertAt F A b t).app i v = y at q
  rw [← r,← q] at h ⊢
  have e := congrArg ((put F A b).app i) h
  change ((insertAt F A b s ≫ attach F A b) ≫ put F A b).app i u =
    ((insertAt F A b t ≫ attach F A b) ≫ put F A b).app i v at e
  rw [insert_attach,insert_attach,up_put,up_put] at e
  obtain ⟨w,l,m⟩ := intersection F A u v e
  let z : {s : Finset J // s < b} := ⟨s.val ⊓ t.val,lt_of_le_of_lt inf_le_left s.property⟩
  rw [← l,← m]
  change (up F A (show z.val ≤ s.val from inf_le_left) ≫ insertAt F A b s).app i w =
    (up F A (show z.val ≤ t.val from inf_le_right) ≫ insertAt F A b t).app i w
  rw [down F A b (s := z) (t := s),down F A b (s := z) (t := t)]

open scoped SSet.modelCategoryQuillen in
theorem matching_fibration (Y : SSet.{u}) [SSet.KanComplex Y] :
    HomotopicalAlgebra.Fibration (Spaces.restrict (attach F A b) Y) := by
  letI := attach_mono F A b
  exact Spaces.restriction_fibration _ _

end GLCFoundations.FieldStages.Weights.FiniteSupport
