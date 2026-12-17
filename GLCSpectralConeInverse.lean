import GLCSpectralPeriodLocalization

/-!
# Extracting a homotopy inverse from a signed cone contraction

For the cone Y ⊕ X[1] of f, the lower-left block of a contracting
homotopy is the inverse. The two diagonal blocks give the homotopies
with opposite signs. This construction works without K-projectivity.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y Z : DG k}

variable (f : X ⟶ Y) (t : Primitive (𝟙 (dgCone f)))

def coneInverse : Y ⟶ X :=
  ⟨(LinearMap.snd k _ _).comp (t.h.comp (LinearMap.inl k _ _)), by
    refine ⟨?_,?_,?_⟩
    · intro j y hy
      have e : (t.h (y,0)).2 ∈ X.M.gr (j-1+1) :=
        (t.degree j (y,0) ⟨hy, Submodule.zero_mem _⟩).2
      rwa [sub_add_cancel] at e
    · intro y
      have e : (t.h (Y.M.act y,-X.M.act 0)).2 = - -X.M.act (t.h (y,0)).2 :=
        congrArg Prod.snd (t.act (y,0))
      rw [map_zero,neg_zero,neg_neg] at e
      exact e
    · intro y
      have e : -X.M.diff (t.h (y,0)).2 + (t.h (Y.M.diff y + f.val 0,-X.M.diff 0)).2 = 0 :=
        congrArg Prod.snd (t.eqn (y,0))
      rw [map_zero,add_zero,map_zero,neg_zero] at e
      exact (neg_add_eq_zero.mp e).symm⟩

theorem coneInverse_left : DGht (f ≫ coneInverse f t) (𝟙 X) := by
  refine ⟨(LinearMap.snd k _ _).comp (t.h.comp (LinearMap.inr k _ _)),?_,?_,?_⟩
  · intro j x hx
    have e : (t.h (0,x)).2 ∈ X.M.gr (j-1-1+1) :=
      (t.degree (j-1) (0,x) ⟨Submodule.zero_mem _,by simpa⟩).2
    rwa [sub_add_cancel] at e
  · intro x
    have e : (t.h (Y.M.act 0,-X.M.act x)).2 = - -X.M.act (t.h (0,x)).2 :=
      congrArg Prod.snd (t.act (0,x))
    rw [map_zero,neg_neg,show ((0,-X.M.act x) : Y.V × X.V) = -(0,X.M.act x) by simp,
      map_neg,Prod.snd_neg] at e
    have h := congrArg Neg.neg e
    rw [neg_neg] at h
    exact h
  · intro x
    have e : -X.M.diff (t.h (0,x)).2 + (t.h (Y.M.diff 0 + f.val x,-X.M.diff x)).2 = x :=
      congrArg Prod.snd (t.eqn (0,x))
    rw [map_zero,zero_add,show (f.val x,-X.M.diff x) = (f.val x,0) - (0,X.M.diff x) by simp,
      map_sub,Prod.snd_sub] at e
    change X.M.diff (t.h (0,x)).2 + (t.h (0,X.M.diff x)).2 = (t.h (f.val x,0)).2 - x
    apply eq_sub_iff_add_eq.mpr
    conv => lhs; rhs; rw [← e]
    abel

theorem coneInverse_right : DGht (coneInverse f t ≫ f) (𝟙 Y) := by
  refine ⟨-((LinearMap.fst k _ _).comp (t.h.comp (LinearMap.inl k _ _))),?_,?_,?_⟩
  · intro j y hy
    exact Submodule.neg_mem _ (t.degree j (y,0) ⟨hy,Submodule.zero_mem _⟩).1
  · intro y
    have e : (t.h (Y.M.act y,-X.M.act 0)).1 = -Y.M.act (t.h (y,0)).1 :=
      congrArg Prod.fst (t.act (y,0))
    rw [map_zero,neg_zero] at e
    change -(t.h (Y.M.act y,0)).1 = -Y.M.act (-(t.h (y,0)).1)
    rw [e,map_neg]
  · intro y
    have e : Y.M.diff (t.h (y,0)).1 + f.val (t.h (y,0)).2 +
        (t.h (Y.M.diff y + f.val 0,-X.M.diff 0)).1 = y :=
      congrArg Prod.fst (t.eqn (y,0))
    rw [map_zero,add_zero,map_zero,neg_zero] at e
    change Y.M.diff (-(t.h (y,0)).1) + -(t.h (Y.M.diff y,0)).1 = f.val (t.h (y,0)).2 - y
    rw [map_neg]
    apply eq_sub_iff_add_eq.mpr
    conv => lhs; rhs; rw [← e]
    abel

theorem contractible_cone_inverse
    (h : DGht (𝟙 (dgCone f)) (dgZero k _ _)) :
    ∃ g : Y ⟶ X, DGht (f ≫ g) (𝟙 X) ∧ DGht (g ≫ f) (𝟙 Y) := by
  obtain ⟨s,hd,ha,he⟩ := h
  let u : Primitive (𝟙 (dgCone f)) := ⟨s,hd,ha,fun p => (he p).trans (sub_zero _)⟩
  exact ⟨coneInverse f u,coneInverse_left f u,coneInverse_right f u⟩

/-- With K-projective endpoints even an acyclic cone suffices. -/
theorem acyclic_cone_inverse (hx : KSource X) (hy : KSource Y) (hc : acyclic (dgCone f).M) :
    ∃ g : Y ⟶ X, DGht (f ≫ g) (𝟙 X) ∧ DGht (g ≫ f) (𝟙 Y) := by
  have hf : qis k f := by
    constructor
    · intro j y h dy
      have e : (dgCone f).M.diff (y,0) = 0 := by
        change (Y.M.diff y + f.val 0,-X.M.diff 0) = (0,0)
        rw [dy,map_zero,map_zero,add_zero,neg_zero]
      obtain ⟨⟨b,a⟩,⟨hb,ha⟩,eq⟩ := hc j (y,0) ⟨h,Submodule.zero_mem _⟩ e
      have h' : a ∈ X.M.gr (j-1+1) := ha
      rw [sub_add_cancel] at h'
      exact ⟨a,h',neg_eq_zero.mp (congrArg Prod.snd eq),b,hb,congrArg Prod.fst eq⟩
    · rintro j x h dx ⟨b,hb,db⟩
      have e : (dgCone f).M.diff (b,-x) = 0 := by
        change (Y.M.diff b + f.val (-x),-X.M.diff (-x)) = (0,0)
        rw [db,map_neg,add_neg_cancel,map_neg,dx,neg_zero,neg_zero]
      obtain ⟨⟨_,a⟩,⟨_,ha⟩,eq⟩ := hc (j-1) (b,-x) ⟨hb,Submodule.neg_mem _ (by simpa)⟩ e
      have h' : a ∈ X.M.gr (j-1-1+1) := ha
      rw [sub_add_cancel] at h'
      exact ⟨a,h',neg_injective (congrArg Prod.snd eq)⟩
  obtain ⟨g,hg⟩ := hy.1 f hf (𝟙 Y)
  have hi := (dgRelation Y Y).iseqv.symm hg
  refine ⟨g,hx.2 f hf _ _ ?_,hi⟩
  obtain ⟨s,hd,ha,he⟩ := show DGht (g ≫ f) (𝟙 Y) from hi
  exact ⟨s.comp f.val,fun j x h => hd j _ (f.property.1 _ _ h),
    fun x => by rw [LinearMap.comp_apply,f.property.2.1,ha]; rfl,
    fun x => by rw [LinearMap.comp_apply,LinearMap.comp_apply,f.property.2.2]; exact he _⟩

end
end GLCSpectral
