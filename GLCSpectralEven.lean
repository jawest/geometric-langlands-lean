import GLCSpectralLocalization

/-!
# Strict representatives for each even shift of the resolution
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] {X Y Z : DG k}

abbrev evenObj (n : ℤ) (A : DG k) : DG k where
  V := A.V
  M := { A.M with
    gr := fun j => A.M.gr (j+2*n)
    up := by
      intro j x h
      rw [add_right_comm]
      exact A.M.up _ _ h
    down := by
      intro j x h
      rw [show j-1+2*n = j+2*n-1 by omega]
      exact A.M.down _ _ h }
  generate R hz ha hg := A.generate R hz ha fun j x h => hg (j-2*n) x (by simpa)
  separate j x hx h := A.separate _ x hx fun l hl =>
    h l fun i hi y hy => hl (i+2*n) (by omega) y hy

def evenFunctor (K : Type u) [Field K] (n : ℤ) : DG K ⥤ DG K where
  obj := evenObj n
  map f := ⟨f.val, fun _ _ h => f.property.1 _ _ h, f.property.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem even_qis (n : ℤ) (f : X ⟶ Y) (hf : qis k f) : qis k ((evenFunctor k n).map f) := by
  constructor
  · intro j y hy hd
    obtain ⟨x, hx, he, z, hz, h⟩ := hf.1 (j+2*n) y hy hd
    refine ⟨x,hx,he,z,?_,h⟩
    change z ∈ Y.M.gr (j-1+2*n)
    rwa [show j-1+2*n = j+2*n-1 by omega]
  · rintro j x hx hd ⟨z,hz,he⟩
    have h : j-1+2*n = j+2*n-1 := by omega
    obtain ⟨t, ht, hu⟩ := hf.2 (j+2*n) x hx hd ⟨z, by rw [← h]; exact hz, he⟩
    exact ⟨t, by change t ∈ X.M.gr (j-1+2*n); rwa [h], hu⟩

abbrev shiftedP (K : Type u) [Field K] (n : ℕ) : DG K := evenObj n (resolved K)

def unshift {n : ℕ} (f : shiftedP k n ⟶ X) :
    resolved k ⟶ (evenFunctor k (-n)).obj X :=
  ⟨f.val, fun j x hx => by
    change f.val x ∈ X.M.gr (j+2*(-(n : ℤ)))
    apply f.property.1
    change x ∈ piece k (j+2*(-(n : ℤ))+2*n)
    rwa [show j+2*(-(n : ℤ))+2*n = j by omega], f.property.2⟩

def reshift (n : ℕ) (f : resolved k ⟶ (evenFunctor k (-n)).obj X) :
    shiftedP k n ⟶ X :=
  ⟨f.val, fun j x hx => by
    have h : f.val x ∈ X.M.gr (j+2*n+2*(-(n : ℤ))) := f.property.1 _ _ hx
    rwa [show j+2*n+2*(-(n : ℤ)) = j by omega] at h, f.property.2⟩

theorem unshift_ht {n : ℕ} {f g : shiftedP k n ⟶ X}
    (e : homotopic ((evenFunctor k (-n)).obj X).M (unshift f).val (unshift g).val) :
    DGht f g := by
  obtain ⟨h,hd,ha,he⟩ := (ht_iff (unshift f) (unshift g)).mp e
  refine ⟨h, fun j x hx => ?_, ha, he⟩
  have hu : h x ∈ X.M.gr (j+2*n-1+2*(-(n : ℤ))) := hd _ _ hx
  rwa [show j+2*n-1+2*(-(n : ℤ)) = j-1 by omega] at hu

theorem shifted_lifts (K : Type u) [Field K] (n : ℕ) : lifts (shiftedP K n) := by
  intro A B w hw f
  obtain ⟨g, hg⟩ := lift_qis _ (even_qis (-n) w hw) (unshift f)
  exact ⟨reshift n g, unshift_ht (f := f) (g := reshift n g ≫ w) hg⟩

def shiftedAug (K : Type u) [Field K] (n : ℕ) : shiftedP K n ⟶ point K n :=
  ⟨proj K, fun _ x hx => (shifted_degree _ _ _).mpr (fun h =>
    (projection K).2.2 _ h x hx), (augmentation K).property.2⟩

theorem shiftedAug_qis (K : Type u) [Field K] (n : ℕ) : qis K (shiftedAug K n) := by
  have e (j : ℤ) (y : K) : y ∈ (point K n).M.gr j ↔
      y ∈ (evenObj n (point K 0)).M.gr j := by
    change y ∈ (shifted K n).gr j ↔ y ∈ (shifted K 0).gr (j+2*n)
    simp [shifted_degree]
  have h := even_qis n _ (augmentation_qis K)
  constructor
  · intro j y hy hd
    obtain ⟨x,hx,he,z,hz,ht⟩ := h.1 j y ((e _ _).mp hy) hd
    exact ⟨x,hx,he,z,(e _ _).mpr hz,ht⟩
  · rintro j x hx hd ⟨z,hz,ht⟩
    exact h.2 j x hx hd ⟨z,(e _ _).mp hz,ht⟩

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

theorem shifted_detect {n : ℕ} (f g : shiftedP k n ⟶ X) (h : L.map f = L.map g) :
    DGht f g := by
  let T := evenFunctor k (-n)
  let F := T ⋙ resolvedHom k
  have hi : (qis k).IsInvertedBy F := fun _ _ w hw =>
    resolved_inverts k _ (even_qis (-n) w hw)
  let e := Localization.fac F hi L
  have he : F.map f = F.map g := by
    apply (cancel_epi (e.hom.app (shiftedP k n))).mp
    rw [← e.hom.naturality, ← e.hom.naturality]
    simp only [Functor.comp_map, h]
  exact unshift_ht (f := f) (g := g) (Quotient.exact (s := resolvedRelation (T.obj X))
    (a := unshift f) (b := unshift g) (congrFun he
      (Quotient.mk (resolvedRelation (T.obj (shiftedP k n))) (unshift (𝟙 _)))))

end
end GLCSpectral
