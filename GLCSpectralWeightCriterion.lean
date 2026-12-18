import GLCSpectralWeightUnion

/-! # The finite support criterion and invariance under character changes -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

theorem compact_iff (X : Derived k) :
    Compact.{_,_,u} X ↔ (support X).Finite ∧
      ∀ d ∈ support X, Compact.{_,_,u} (X d) :=
  ⟨fun h => ⟨compact_support X h,fun d _ => compact_component X h d⟩,
    fun h => of_finite_support X h.1 h.2⟩

theorem single_iff (A : DG k) (a : ℤ) :
    Compact.{_,_,u} ((localize k).obj (single a A)) ↔
      Compact.{_,_,u} ((qis k).Q.obj A) := by
  constructor
  · intro h
    have e := compact_component _ h a
    rwa [at_weight] at e
  · intro h
    have eq (d : ℤ) (hd : d ∈ support ((localize k).obj (single a A))) : d = a :=
      by_contra fun hn => hd (off a A hn)
    refine of_finite_support _ ((Set.finite_singleton a).subset (fun d hd => eq d hd)) ?_
    intro d hd
    rw [eq d hd,at_weight]
    exact h

theorem reindex_compact (X : Derived k) (e : ℤ ≃ ℤ) (h : Compact.{_,_,u} X) :
    Compact.{_,_,u} (X ∘ e) :=
  of_finite_support _ ((compact_support X h).preimage e.injective.injOn)
    (fun d _ => compact_component X h (e d))

theorem reindex_iff (X : Derived k) (e : ℤ ≃ ℤ) :
    Compact.{_,_,u} (X ∘ e) ↔ Compact.{_,_,u} X := by
  refine ⟨fun h => ?_,reindex_compact X e⟩
  have he := reindex_compact (X ∘ e) e.symm h
  rwa [show (X ∘ e) ∘ e.symm = X from funext (fun d =>
    congrArg X (e.apply_symm_apply d))] at he

theorem move_iff (X : Derived k) (m : ℤ) :
    Compact.{_,_,u} ((move m).obj X) ↔ Compact.{_,_,u} X :=
  reindex_iff X ⟨fun d => d-m,fun d => d+m,fun d => sub_add_cancel d m,fun d => add_sub_cancel_right d m⟩

theorem move_support (X : Derived k) (m : ℤ) :
    support ((move m).obj X) = (fun d => d+m) '' support X := by
  ext d
  constructor
  · intro h
    exact ⟨d-m,h,sub_add_cancel d m⟩
  · rintro ⟨i,hi,rfl⟩
    change i+m-m ∈ support X
    rwa [add_sub_cancel_right]

end
end GLCSpectral.Weight
