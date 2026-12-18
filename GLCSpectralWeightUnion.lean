import GLCSpectralWeightNecessity

/-! # Combining finite factorization supports by a finite union -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

variable {F : I → C} {c : Cofan F} {Y : C} {f : Y ⟶ c.pt}

/-- A finite factor can be enlarged to any larger subfamily, with
any choice of coproduct and comparison having the prescribed legs. -/
theorem enlarge (h : FiniteThrough c f) :
    ∃ T : Finset I, ∀ S : Finset I, T ⊆ S →
    ∀ b : Cofan (fun i : S => F i.val), ∀ j : b.pt ⟶ c.pt,
      (∀ i, b.inj i ≫ j = c.inj i.val) → ∃ g : Y ⟶ b.pt, g ≫ j = f := by
  obtain ⟨T,t,⟨ht⟩,q,v,hv,e⟩ := h
  refine ⟨T,?_⟩
  intro S hS b j hj
  let u (i : T) : F i.val ⟶ b.pt := b.inj ⟨i.val,hS i.property⟩
  have he : Cofan.IsColimit.desc ht u ≫ j = v := by
    apply Cofan.IsColimit.hom_ext ht
    intro i
    rw [← Category.assoc,Cofan.IsColimit.fac,hv]
    exact hj ⟨i.val,hS i.property⟩
  exact ⟨q ≫ Cofan.IsColimit.desc ht u,by rw [Category.assoc,he,e]⟩

variable {J : Type u} [DecidableEq J] (G : J → Family k)
    (X : Derived k) (f : X ⟶ (sumCofan G).pt)

theorem weight_bound (d : ℤ)
    (h : ¬IsZero (X d) → Compact.{_,_,u} (X d)) :
    ∃ T : Finset J, ∀ S : Finset J, T ⊆ S →
      ∃ g : X d ⟶ (sumCofan (fun i : S => G i.val)).pt d, g ≫ sumLeg G S d = f d := by
  by_cases hz : IsZero (X d)
  · exact ⟨∅,fun _ _ => ⟨hz.to_ _,hz.eq_of_src _ _⟩⟩
  have he := h hz _ _ (component (sumCofan G) d)
    (localizedSum (qis k).Q (fun i => G i d)) (f d)
  obtain ⟨T,hT⟩ := enlarge he
  exact ⟨T,fun S hS => hT S hS (component (sumCofan (fun i : S => G i.val)) d)
    (sumLeg G S d) (fun i => congrFun (sumLeg_fac G S i) d)⟩

theorem finite_union (hs : (support X).Finite)
    (hc : ∀ d ∈ support X, Compact.{_,_,u} (X d)) : FiniteThrough (sumCofan G) f := by
  classical
  choose T hT using fun d => weight_bound G X f d (hc d)
  let S := hs.toFinset.biUnion T
  let b := sumCofan (fun i : S => G i.val)
  have aux (d : ℤ) : ∃ g : X d ⟶ b.pt d, g ≫ sumLeg G S d = f d := by
    by_cases hd : d ∈ support X
    · apply hT d S
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨d,hs.mem_toFinset.mpr hd,hj⟩
    · have hz : IsZero (X d) := not_not.mp hd
      exact ⟨hz.to_ _,hz.eq_of_src _ _⟩
  choose g hg using aux
  exact ⟨S,b,⟨sumColimit _⟩,g,sumLeg G S,sumLeg_fac G S,funext hg⟩

theorem of_finite_support (hs : (support X).Finite)
    (hc : ∀ d ∈ support X, Compact.{_,_,u} (X d)) : Compact.{_,_,u} X := by
  classical
  intro K F
  obtain ⟨H,rfl⟩ := present F
  intro t ht f
  exact via_chosen (sumColimit H) ht f (fun g => finite_union H X g hs hc)

end
end GLCSpectral.Weight
