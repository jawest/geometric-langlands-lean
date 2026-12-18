import GLCSpectralWeightFunctor

/-! # The coefficient projectors split as actual exterior dg submodules -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}
open scoped TensorProduct DirectSum
open LaurentPolynomial
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable (A : Coacted k) (d : ℤ)

def fixed : Submodule k A.base.V where
  carrier := {x | (project A d).val x = x}
  zero_mem' := map_zero _
  add_mem' hx hy := (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' a x hx := (map_smul _ a x).trans (congrArg (a • ·) hx)

def toFixed : A.base.V →ₗ[k] fixed A d :=
  (project A d).val.codRestrict _ (fun x =>
    (project_product A d d x).trans (if_pos rfl))

theorem fixed_act (x : A.base.V) (h : x ∈ fixed A d) : A.base.M.act x ∈ fixed A d :=
  ((project A d).property.2.1 x).trans (congrArg A.base.M.act h)

theorem fixed_diff (x : A.base.V) (h : x ∈ fixed A d) : A.base.M.diff x ∈ fixed A d :=
  ((project A d).property.2.2 x).trans (congrArg A.base.M.diff h)

def space : DG k where
  V := fixed A d
  M := {
    gr := fun j => (A.base.M.gr j).comap (fixed A d).subtype
    diff := A.base.M.diff.restrict (fixed_diff A d)
    act := A.base.M.act.restrict (fixed_act A d)
    up := fun j x hx => A.base.M.up j x.val hx
    down := fun j x hx => A.base.M.down j x.val hx
    dd := fun x => Subtype.ext (A.base.M.dd x.val)
    aa := fun x => Subtype.ext (A.base.M.aa x.val)
    da := fun x => Subtype.ext (A.base.M.da x.val) }
  generate := by
    intro R hz ha hg x
    have aux : ∀ y, R (toFixed A d y) :=
      A.base.generate (fun y => R (toFixed A d y)) (by simpa using hz)
        (fun y z hy hz => by simpa only [map_add] using ha _ _ hy hz)
        (fun j y hy => hg j _ ((project A d).property.1 _ y hy))
    exact (show toFixed A d x.val = x from Subtype.ext x.property) ▸ aux x.val
  separate := by
    intro j x hx h
    apply Subtype.ext
    exact A.base.separate j x.val hx (fun l hl =>
      h (l.comp (fixed A d).subtype) (fun i hi y hy => hl i hi y.val hy))

def embed : space A d ⟶ A.base :=
  ⟨(fixed A d).subtype,fun _ _ h => h,fun _ => rfl,fun _ => rfl⟩

theorem embed_eigen (x : (space A d).V) :
    A.ρ ((embed A d).val x) = (embed A d).val x ⊗ₜ[k] T d := by
  have he : (project A d).val ((embed A d).val x) = (embed A d).val x :=
    (show ↥(fixed A d) from x).property
  simpa only [he] using project_eigen A d ((embed A d).val x)

def rebuild : realize (space A) ⟶ A :=
  assemble (A := A) (X := space A) (embed A) (embed_eigen A)

theorem rebuild_put (x : (space A d).V) :
    (rebuild A).val.val ((put (space A) d).val x) = (embed A d).val x :=
  assemble_put _ _ _ _

theorem rebuild_component (x : (total (space A)).V) :
    (project A d).val ((rebuild A).val.val x) =
      (embed A d).val ((get (space A) d).val x) := by
  have he := (equivariant_iff _).mp (rebuild A).property d x
  exact he.trans ((congrArg (rebuild A).val.val (extract_tag (space A) x d)).trans
    (rebuild_put A d ((get (space A) d).val x)))

end
end GLCSpectral.Weight
