import GLCLayerDiscrete
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
open scoped Classical
variable {J : Type u} {S X Y K : SSet.{u+1}} {A : K.Subcomplex}
  {n m : ℕ} {t s : SimplexCategoryᵒᵖ}
variable (d : copies J K ⟶ S)

variable (x : ∀ j, (under (part d j)) _⦋0⦌)

/-- Each coordinate is a simplex in the component cocone space
with the chosen colimit cocone prepended. -/
abbrev base (j : J) := Cylinder.out (x j) ≫ targets d j
abbrev tips (j : J) := (targets d j).app _ (x j)

def forgetStart : bundle (base d x) ⟶ bundle (targets d) :=
  send _ _ (fun j => Cylinder.out (x j)) (fun _ => rfl)

def keepTips : bundle (base d x) ⟶ bundle (projections (tips d x)) :=
  send _ _ (fun j => sliced (targets d j) (x j)) (fun j => by
    apply NatTrans.ext
    funext t z
    exact (FunctorToTypes.naturality _ _ (targets d j)
      (SimplexCategory.δ (0 : Fin (t.unop.len+2))).op z.val).symm)

theorem forget_covers (h : ∀ j, IsColimitVertex _ (x j)) : Covers (forgetStart d x) :=
  covers_send _ _ _ _ (fun j => out_covers (anchored_of_initial (h j)))

theorem tips_covers [SSet.Quasicategory S] : Covers (keepTips d x) :=
  covers_send _ _ _ _ (fun _ => sliced_covers _ _ (target_lifts _))

/-- Universal cocones on the components and a coproduct of their tips
produce a universal cocone on the disjoint union. -/
theorem assemble [SSet.Quasicategory S] (h : ∀ j, IsColimitVertex _ (x j))
    (v : (under (points (tips d x))) _⦋0⦌) (hv : IsColimitVertex _ v) :
    ∃ w, IsColimitVertex d w ∧ w.tip = v.tip := by
  let b := pointIso (tips d x)
  let p := decompose d
  have a := forget_covers d x h
  have r := tips_covers d x
  obtain ⟨z,e⟩ := r.point (b.hom.app _ v)
  have l : p.hom.app _ (p.inv.app (op ⦋0⦌) ((forgetStart d x).app _ z)) =
      (forgetStart d x).app _ z := congrFun (NatTrans.congr_app p.inv_hom_id _) _
  refine ⟨p.inv.app _ ((forgetStart d x).app _ z),⟨under_quasi d,fun y => ?_⟩,congrArg Common.tip e⟩
  obtain ⟨w,g⟩ := a.point (p.hom.app _ y)
  let u := b.inv.app _ ((keepTips d x).app _ w)
  have t : b.hom.app _ u = (keepTips d x).app _ w := congrFun (NatTrans.congr_app b.inv_hom_id _) _
  have q := Reflection.contracts_of_iso (Reflection.mapsIso b e.symm t).symm (hv.2 u)
  exact Reflection.contracts_of_iso (Reflection.mapsIso p l g.symm)
    ((a.right z w).down ((r.right z w).up q))

open scoped FieldStages.Weights
open FieldStages.Weights (ambient Ch)
open FieldStages.Weights.Sums (canonical)
variable {k : Type u} [Field k]

theorem discrete_colimit (v : J → (ambient k) _⦋0⦌) : HasColimit (points v) := by
  let F : J → Ch k := fun j => simplicialNerveVertices (v j)
  have e : v = fun j => Right.point (F j) :=
    funext fun j => (Equiv.symm_apply_apply simplicialNerveVertices (v j)).symm
  rw [e]
  exact ⟨canonical F,FieldStages.Weights.Sums.colimit F⟩

theorem union_colimit (D : copies J K ⟶ ambient k)
    (h : ∀ j, HasColimit (part D j)) : HasColimit D := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  choose y hy using h
  obtain ⟨v,hv⟩ := discrete_colimit (tips D y)
  obtain ⟨w,hw,_⟩ := assemble D y hy v hv
  exact ⟨w,hw⟩

end GLCFoundations.CoherentNerve.Cocones.Assembly.Layer
