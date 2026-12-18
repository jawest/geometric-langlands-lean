import GLCSpectralWeightEquivalence
import GLCSpectralWeightLocalization

/-! # The actual weight-space functor and its comparison with strict realization -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

variable {A B : Coacted k}

theorem sends_fixed (f : A ⟶ B) (d : ℤ) (x : A.base.V) (hx : x ∈ fixed A d) :
    f.val.val x ∈ fixed B d :=
  ((equivariant_iff _).mp f.property d x).trans (congrArg f.val.val hx)

def spaceMap (f : A ⟶ B) (d : ℤ) : space A d ⟶ space B d :=
  ⟨f.val.val.restrict (sends_fixed f d),
    fun j _ hx => f.val.property.1 j _ hx,
    fun x => Subtype.ext (f.val.property.2.1 x.val),
    fun x => Subtype.ext (f.val.property.2.2 x.val)⟩

def unpack (k : Type u) [Field k] : Coacted k ⥤ Family k where
  obj := space
  map := spaceMap
  map_id _ := rfl
  map_comp _ _ := rfl

theorem rebuild_natural (f : A ⟶ B) :
    (pack k).map ((unpack k).map f) ≫ (rebuildIso B).hom = (rebuildIso A).hom ≫ f := by
  apply realization_ext (X := space A)
  intro d x
  change (rebuild B).val.val ((realizeMap (X := space A) (Y := space B) (spaceMap f)).val.val
    ((put (space A) d).val x)) = f.val.val ((rebuild A).val.val ((put (space A) d).val x))
  rw [map_put,rebuild_put,rebuild_put]
  rfl

def unpackIso (k : Type u) [Field k] : pack k ⋙ unpack k ≅ 𝟭 (Family k) :=
  NatIso.ofComponents
    (fun X => (pack k).preimageIso (rebuildIso (realize X))) (by
      intro X Y f
      apply (pack k).map_injective
      rw [(pack k).map_comp,(pack k).map_comp]
      simp only [CategoryTheory.Functor.preimageIso_hom,CategoryTheory.Functor.map_preimage]
      exact rebuild_natural ((pack k).map f))

def projectTo (A : Coacted k) (d : ℤ) : A.base ⟶ space A d :=
  ⟨toFixed A d,fun j x hx => (project A d).property.1 j x hx,
    fun x => Subtype.ext ((project A d).property.2.1 x),
    fun x => Subtype.ext ((project A d).property.2.2 x)⟩

theorem project_embed (A : Coacted k) (d : ℤ) (x : (space A d).V) :
    (projectTo A d).val ((embed A d).val x) = x :=
  Subtype.ext (show ↥(fixed A d) from x).property

theorem embed_natural (f : A ⟶ B) (d : ℤ) (x : (space A d).V) :
    (embed B d).val ((spaceMap f d).val x) = f.val.val ((embed A d).val x) := rfl

theorem project_natural (f : A ⟶ B) (d : ℤ) (x : A.base.V) :
    (projectTo B d).val (f.val.val x) = (spaceMap f d).val ((projectTo A d).val x) :=
  Subtype.ext ((equivariant_iff _).mp f.property d x)

end
end GLCSpectral.Weight
