import GLCSpectralWeightUnpack
import Mathlib.CategoryTheory.Localization.Equivalence

/-! # Compactness of strict Laurent coactions in an ordinary localization -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

/-- Test the quasi-isomorphism on the original underlying dg module. -/
def coactedQis (k : Type u) [Field k] : MorphismProperty (Coacted k) :=
  fun _ _ f => qis k f.val

theorem pack_qis {X Y : Family k} (f : X ⟶ Y) (h : familyQis k f) :
    coactedQis k ((pack k).map f) :=
  dgSum_qis (spread X) (G := spread Y) (fun i => f i.down) (fun i => h i.down)

theorem unpack_qis {A B : Coacted k} (f : A ⟶ B) (h : coactedQis k f) :
    familyQis k ((unpack k).map f) := by
  intro d
  change qis k (spaceMap f d)
  constructor
  · intro j y hy dy
    have e : B.base.M.diff ((embed B d).val y) = 0 := by
      rw [← (embed B d).property.2.2,dy,map_zero]
    obtain ⟨x,hx,dx,t,ht,eq⟩ := h.1 j _ ((embed B d).property.1 _ _ hy) e
    refine ⟨(projectTo A d).val x,(projectTo A d).property.1 _ _ hx,?_,
      (projectTo B d).val t,(projectTo B d).property.1 _ _ ht,?_⟩
    · rw [← (projectTo A d).property.2.2,dx,map_zero]
    · have he := congrArg (projectTo B d).val eq
      rw [map_add,(projectTo B d).property.2.2,project_natural,project_embed] at he
      exact he
  · rintro j x hx dx ⟨z,hz,dz⟩
    have e : A.base.M.diff ((embed A d).val x) = 0 := by
      rw [← (embed A d).property.2.2,dx,map_zero]
    have he : B.base.M.diff ((embed B d).val z) = f.val.val ((embed A d).val x) := by
      rw [← (embed B d).property.2.2,dz,embed_natural]
    obtain ⟨t,ht,dt⟩ := h.2 j _ ((embed A d).property.1 _ _ hx) e
      ⟨_,(embed B d).property.1 _ _ hz,he⟩
    exact ⟨(projectTo A d).val t,(projectTo A d).property.1 _ _ ht,by
      rw [← (projectTo A d).property.2.2,dt,project_embed]⟩

def localCoaction (k : Type u) [Field k] : Coacted k ⥤ Derived k := unpack k ⋙ localize k

def localComparison (k : Type u) [Field k] :
    pack k ⋙ localCoaction k ≅ localize k :=
  (CategoryTheory.Functor.associator (pack k) (unpack k) (localize k)).symm ≪≫
    isoWhiskerRight (unpackIso k) (localize k) ≪≫
    CategoryTheory.Functor.leftUnitor (localize k)

instance coacted_localization (k : Type u) [Field k] :
    (localCoaction k).IsLocalization (coactedQis k) := by
  refine CategoryTheory.Functor.IsLocalization.of_equivalence_source (localize k)
    (familyQis k) (localCoaction k) (coactedQis k) (laurentEquivalence k) ?_ ?_
    (localComparison k)
  · intro X Y f hf
    exact ⟨_,_,(pack k).map f,pack_qis f hf,⟨Iso.refl _⟩⟩
  · intro X Y f hf
    exact inverts_family k _ (unpack_qis f hf)

theorem coacted_compact_iff (A : Coacted k) :
    Compact.{_,_,u} ((localCoaction k).obj A) ↔
      {i : ℤ | ¬IsZero ((qis k).Q.obj (space A i))}.Finite ∧
      ∀ i : ℤ, ¬IsZero ((qis k).Q.obj (space A i)) →
        Compact.{_,_,u} ((qis k).Q.obj (space A i)) :=
  compact_iff _

end
end GLCSpectral.Weight
