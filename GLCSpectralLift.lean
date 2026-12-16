import GLCSpectralDG

/-!
# Lifting along quasi-isomorphisms out of the semifree resolution

Use the actual signed cone as a mixed target of the K-projectivity test.
The two lifts use degrees 0 and −1 respectively.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

/-- Degree −1 homotopy written pointwise. -/
theorem ht_iff (f g : resolved k ⟶ X) :
    homotopic X.M f.val g.val ↔ ∃ h : P k →ₗ[k] X.V,
      (∀ j, ∀ x ∈ piece k j, h x ∈ X.M.gr (j-1)) ∧
      (∀ x, h ((ε : k[ε]) • x) = -X.M.act (h x)) ∧
      ∀ x, X.M.diff (h x) + h (d k x) = f.val x - g.val x := by
  simp only [homotopic, signed, sub_eq_add_neg (b := (1 : ℤ))]
  constructor
  · rintro ⟨h, ⟨hd, ha⟩, he⟩
    refine ⟨h, hd, ?_, fun x => ?_⟩
    · simpa [sign] using ha
    · simpa [homDiff, sign] using DFunLike.congr_fun he x
  · rintro ⟨h, hd, ha, he⟩
    refine ⟨h, ⟨hd, by simpa [sign] using ha⟩, ?_⟩
    apply LinearMap.ext
    intro x
    simpa [homDiff, sign] using he x

theorem map_act (f : resolved k ⟶ X) (x : P k) :
    f.val ((ε : k[ε]) • x) = X.M.act (f.val x) := f.property.2.1 x

theorem map_d (f : resolved k ⟶ X) (x : P k) :
    f.val (d k x) = X.M.diff (f.val x) := f.property.2.2 x

def mixedCone (w : X ⟶ Y) : Mixed k (Y.V × X.V) where
  gr j := (Y.M.gr j).prod (X.M.gr (j+1))
  diff := {
    toFun p := (Y.M.diff p.1 + w.val p.2, -X.M.diff p.2)
    map_add' := by intros; ext <;> simp <;> abel
    map_smul' := by intros; ext <;> simp [smul_add] }
  act := {
    toFun p := (Y.M.act p.1, -X.M.act p.2)
    map_add' := by intros; ext <;> simp ; abel
    map_smul' := by intros; ext <;> simp }
  up j p h := ⟨Submodule.add_mem _ (Y.M.up _ _ h.1) (w.property.1 _ _ h.2),
    Submodule.neg_mem _ (X.M.up _ _ h.2)⟩
  down := by
    intro j p h
    refine ⟨Y.M.down _ _ h.1, Submodule.neg_mem _ ?_⟩
    rw [show j-1+1 = j+1-1 by omega]
    exact X.M.down _ _ h.2
  dd p := by simp [X.M.dd, Y.M.dd, w.property.2.2]
  aa p := by simp [X.M.aa, Y.M.aa]
  da p := by ext <;> simp [X.M.da, Y.M.da, w.property.2.1] ; abel

theorem cone_acyclic (w : X ⟶ Y) (hw : qis k w) : acyclic (mixedCone w) := by
  rintro j ⟨y,x⟩ ⟨hy,hx⟩ h
  change (Y.M.diff y + w.val x, -X.M.diff x) = (0,0) at h
  have he := congrArg Prod.fst h
  change Y.M.diff y + w.val x = 0 at he
  have hd : X.M.diff x = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
  obtain ⟨t, ht, htx⟩ := hw.2 (j+1) x hx hd
    ⟨-y, by simpa using Submodule.neg_mem _ hy, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right he⟩
  rw [add_sub_cancel_right] at ht
  have hcycle : Y.M.diff (y + w.val t) = 0 := by
    rw [map_add, ← w.property.2.2, htx, he]
  obtain ⟨z, hz, hdz, s, hs, hsz⟩ := hw.1 j _ (Submodule.add_mem _ hy (w.property.1 _ _ ht)) hcycle
  refine ⟨(s, z-t), ⟨hs, by rw [sub_add_cancel]; exact Submodule.sub_mem _ hz ht⟩, ?_⟩
  change (Y.M.diff s + w.val (z-t), -X.M.diff (z-t)) = (y,x)
  rw [map_sub, ← add_sub_assoc, hsz, add_sub_cancel_right, map_sub, hdz, htx, zero_sub, neg_neg]

theorem lift_qis (w : X ⟶ Y) (hw : qis k w) (f : resolved k ⟶ Y) :
    ∃ g : resolved k ⟶ X, homotopic Y.M f.val (g ≫ w).val := by
  let u := f.val.prod (0 : P k →ₗ[k] X.V)
  have hu : signed (mixedCone w) 0 u := by
    constructor
    · intro j x hx
      rw [add_zero]
      exact ⟨f.property.1 j x hx, Submodule.zero_mem _⟩
    · intro x
      simp [u, mixedCone, sign, map_act]
      exact map_act f x
  have hc : homDiff (mixedCone w) 0 u = 0 := by
    apply LinearMap.ext
    intro x
    simp [homDiff, sign, u, mixedCone, map_d]
    exact sub_eq_zero.mpr (map_d f x).symm
  obtain ⟨h, hh, he⟩ := k_projective _ (cone_acyclic w hw) hu hc
  have ha (x : P k) : h ((ε : k[ε]) • x) = (-Y.M.act (h x).1, X.M.act (h x).2) := by
    simpa [mixedCone, sign] using hh.2 x
  have hd (x : P k) : (Y.M.diff (h x).1 + w.val (h x).2 + (h (d k x)).1,
      -X.M.diff (h x).2 + (h (d k x)).2) = (f.val x,0) := by
    have e := DFunLike.congr_fun he x
    simp [homDiff, mixedCone, sign, u] at e
    exact e
  let g : resolved k ⟶ X := ⟨(LinearMap.snd k Y.V X.V).comp h, by
    refine ⟨fun j x hx => ?_, fun x => congrArg Prod.snd (ha x), fun x => ?_⟩
    · have ht : (h x).2 ∈ X.M.gr (j+(0-1)+1) := (hh.1 j x hx).2
      simpa using ht
    · exact neg_add_eq_zero.mp (congrArg Prod.snd (hd x)) |>.symm⟩
  refine ⟨g, (ht_iff f (g ≫ w)).mpr ⟨(LinearMap.fst k Y.V X.V).comp h, fun j x hx =>
    (hh.1 j x hx).1, fun x => congrArg Prod.fst (ha x), fun x => ?_⟩⟩
  change Y.M.diff (h x).1 + (h (d k x)).1 = f.val x - w.val (h x).2
  apply eq_sub_iff_add_eq.mpr
  rw [add_right_comm]
  exact congrArg Prod.fst (hd x)

theorem reflect_qis (w : X ⟶ Y) (hw : qis k w) (f g : resolved k ⟶ X)
    (e : homotopic Y.M (f ≫ w).val (g ≫ w).val) : homotopic X.M f.val g.val := by
  obtain ⟨h, hd, ha, he⟩ := (ht_iff _ _).mp e
  let u : P k →ₗ[k] Y.V × X.V := h.prod (g.val - f.val)
  have hu : signed (mixedCone w) (-1) u := by
    constructor
    · intro j x hx
      refine ⟨hd j x hx, ?_⟩
      rw [show j + -1 + 1 = j by omega]
      exact Submodule.sub_mem _ (g.property.1 j x hx) (f.property.1 j x hx)
    · intro x
      apply Prod.ext
      · simpa [u, mixedCone, sign] using ha x
      · simp [u, mixedCone, sign]
        rw [map_act g x, map_act f x]
  have hc : homDiff (mixedCone w) (-1) u = 0 := by
    apply LinearMap.ext
    intro x
    have ex : Y.M.diff (h x) + h (d k x) = w.val (f.val x) - w.val (g.val x) := he x
    apply Prod.ext
    · simp [homDiff, mixedCone, sign, u]
      rw [add_right_comm, ex]
      abel
    · simp [homDiff, mixedCone, sign, u]
      rw [map_d g x, map_d f x]
      abel
  obtain ⟨t, ht, eq⟩ := k_projective _ (cone_acyclic w hw) hu hc
  refine (ht_iff f g).mpr ⟨(LinearMap.snd k Y.V X.V).comp t, ?_, ?_, ?_⟩
  · intro j x hx
    have h' : (t x).2 ∈ X.M.gr (j+(-1-1)+1) := (ht.1 j x hx).2
    rwa [show j+(-1-1)+1 = j-1 by omega] at h'
  · intro x
    have h' := congrArg Prod.snd (ht.2 x)
    norm_num [mixedCone, sign] at h'
    exact h'
  · intro x
    have h' := congrArg Prod.snd (DFunLike.congr_fun eq x)
    norm_num [homDiff, mixedCone, sign, u] at h'
    change X.M.diff (t x).2 + (t (d k x)).2 = f.val x - g.val x
    rw [← neg_sub (g.val x), ← h']
    abel

end
end GLCSpectral
