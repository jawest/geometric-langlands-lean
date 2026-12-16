import GLCSpectralLift

/-!
# A cylinder for the exterior action

The last two coordinates form a disk with differential (y,z) ↦ (z,0).
The shifted coordinate carries the negative ε action.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

abbrev cylinder (A : DG k) : DG k where
  V := A.V × A.V × A.V
  M := {
    gr := fun i => (A.M.gr i).prod ((A.M.gr i).prod (A.M.gr (i+1)))
    diff := {
      toFun p := (A.M.diff p.1, p.2.2, 0)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
    act := {
      toFun p := (A.M.act p.1, A.M.act p.2.1, -A.M.act p.2.2)
      map_add' := by intros; ext <;> simp; abel
      map_smul' := by intros; simp }
    up := fun _ _ h => ⟨A.M.up _ _ h.1, h.2.2, Submodule.zero_mem _⟩
    down := by
      intro j _ h
      refine ⟨A.M.down _ _ h.1, A.M.down _ _ h.2.1, Submodule.neg_mem _ ?_⟩
      rw [show j-1+1 = j+1-1 by omega]
      exact A.M.down _ _ h.2.2
    dd := by intro p; simp [A.M.dd]
    aa := by intro p; simp [A.M.aa]
    da := by intro p; simp [A.M.da] }
  generate := by
    rintro R hz ha hg ⟨x,y,z⟩
    have h1 : R (x,0,0) := by
      apply A.generate (fun t => R (t,0,0)) hz _ _ x
      · intro a b u v
        simpa using ha _ _ u v
      · exact fun j a h => hg j _ ⟨h, Submodule.zero_mem _, Submodule.zero_mem _⟩
    have h2 : R (0,y,0) := by
      apply A.generate (fun t => R (0,t,0)) hz _ _ y
      · intro a b u v
        simpa using ha _ _ u v
      · exact fun j a h => hg j _ ⟨Submodule.zero_mem _, h, Submodule.zero_mem _⟩
    have h3 : R (0,0,z) := by
      apply A.generate (fun t => R (0,0,t)) hz _ _ z
      · intro a b u v
        simpa using ha _ _ u v
      · exact fun j a h => hg (j-1) _ ⟨Submodule.zero_mem _, Submodule.zero_mem _, by simpa⟩
    simpa using ha _ _ h1 (ha _ _ h2 h3)
  separate := by
    rintro j ⟨x,y,z⟩ ⟨hx,hy,hz⟩ h
    refine Prod.ext (A.separate j x hx ?_) (Prod.ext (A.separate j y hy ?_)
      (A.separate (j+1) z hz ?_))
    · exact fun l hl => h (l.comp (LinearMap.fst k _ _)) (fun i hi _ hu => hl i hi _ hu.1)
    · exact fun l hl => h (l.comp ((LinearMap.fst k _ _).comp (LinearMap.snd k _ _)))
        (fun i hi _ hu => hl i hi _ hu.2.1)
    · exact fun l hl => h (l.comp ((LinearMap.snd k _ _).comp (LinearMap.snd k _ _)))
        (fun i hi _ hu => hl (i+1) (by omega) _ hu.2.2)

def retractCyl (A : DG k) : cylinder A ⟶ A :=
  ⟨LinearMap.fst k _ _, fun _ _ h => h.1, fun _ => rfl, fun _ => rfl⟩

theorem retract_qis (A : DG k) : qis k (retractCyl A) := by
  constructor
  · intro j x hx hd
    exact ⟨(x,0,0), ⟨hx, Submodule.zero_mem _, Submodule.zero_mem _⟩,
      Prod.ext hd rfl, 0, Submodule.zero_mem _, by rw [map_zero, zero_add]; rfl⟩
  · rintro j ⟨x,y,z⟩ ⟨_,hy,_⟩ hd ⟨a,ha,he⟩
    have hz : z = 0 := congrArg (fun p => p.2.1) hd
    refine ⟨(a,0,y), ⟨ha, Submodule.zero_mem _, by simpa⟩, ?_⟩
    exact Prod.ext he (Prod.ext rfl hz.symm)

def side (A : DG k) (b : k) : A ⟶ cylinder A :=
  ⟨LinearMap.id.prod ((b • LinearMap.id).prod (b • A.M.diff)), by
    refine ⟨fun i x hx => ⟨hx, Submodule.smul_mem _ _ hx,
      Submodule.smul_mem _ _ (A.M.up _ _ hx)⟩, ?_, ?_⟩
    · intro x
      simp [cylinder, A.M.da]
    · intro x
      simp [cylinder, A.M.dd]⟩

def DGht (f g : Y ⟶ X) : Prop :=
  ∃ h : Y.V →ₗ[k] X.V,
    (∀ j, ∀ x ∈ Y.M.gr j, h x ∈ X.M.gr (j-1)) ∧
    (∀ x, h (Y.M.act x) = -X.M.act (h x)) ∧
    ∀ x, X.M.diff (h x) + h (Y.M.diff x) = f.val x - g.val x

theorem cylinder_map (f g : Y ⟶ X) (e : DGht f g) :
    ∃ F : cylinder Y ⟶ X, side _ 1 ≫ F = f ∧ side _ 0 ≫ F = g := by
  obtain ⟨h, hd, ha, he⟩ := e
  let u : (Y.V × Y.V × Y.V) →ₗ[k] X.V :=
    g.val.comp (LinearMap.fst k _ _) +
    (X.M.diff.comp h).comp ((LinearMap.fst k _ _).comp (LinearMap.snd k _ _)) +
    h.comp ((LinearMap.snd k _ _).comp (LinearMap.snd k _ _))
  have hu : dgMap (cylinder Y).M X.M u := by
    constructor
    · rintro i ⟨x,y,z⟩ ⟨hx,hy,hz⟩
      refine Submodule.add_mem _ (Submodule.add_mem _ (g.property.1 _ _ hx) ?_) ?_
      · simpa using X.M.up _ _ (hd i y hy)
      · simpa using hd (i+1) z hz
    constructor
    · rintro ⟨x,y,z⟩
      change g.val (Y.M.act x) + X.M.diff (h (Y.M.act y)) +
        h (-(Y.M.act z)) = X.M.act (g.val x + X.M.diff (h y) + h z)
      rw [g.property.2.1, ha, map_neg, map_neg, ha, X.M.da, neg_neg, neg_neg, map_add, map_add]
    · rintro ⟨x,y,z⟩
      change g.val (Y.M.diff x) + X.M.diff (h z) + h 0 =
        X.M.diff (g.val x + X.M.diff (h y) + h z)
      rw [g.property.2.2, map_zero, add_zero, map_add, map_add, X.M.dd, add_zero]
  refine ⟨⟨u, hu⟩, ?_, ?_⟩
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g.val x + X.M.diff (h ((1 : k) • x)) + h ((1 : k) • Y.M.diff x) = f.val x
    rw [one_smul, one_smul, add_assoc, he, add_sub_cancel]
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g.val x + X.M.diff (h ((0 : k) • x)) + h ((0 : k) • Y.M.diff x) = g.val x
    simp

end
end GLCSpectral
