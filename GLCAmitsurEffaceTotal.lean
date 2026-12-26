import GLCAmitsurEffacePrism

/-! Signed target-changing homotopy for normalized rows. -/
open CategoryTheory Simplicial
namespace GLCAmitsurEfface
open GLCAmitsurWord GLCAmitsurWord.Word
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}

theorem eff_insert_signed (o : Bool) (u : l ⟶ T i) (x : Row B X Y l) :
    eff_insertAt u (signed o x) = -signed (!o) (eff_insertAt u x) := by
  funext j w
  simp [eff_insertAt, eff_stretch, prefixRow, signed, len, len_raise, axis_step, axis_post]

theorem eff_prism_signed (o : Bool) (x : Row B X Y i) :
    eff_prism (signed o x) = -signed (!o) (eff_prism x) := by
  funext j w
  induction w generalizing o with
  | nil => simp only [eff_prism, eff_insert_signed, Pi.neg_apply, signed]
  | @cons i j k a w ih =>
    have p : prefixRow a (signed o x) = -signed (!o) (prefixRow a x) := by
      funext l v; simp [prefixRow, signed, len, axis_step]
    have z : eff_prism (-signed (!o) (prefixRow a x)) =
        -eff_prism (signed (!o) (prefixRow a x)) := by
      have t := eff_prism_sub (0 : Row B X Y j) 0
      rw [sub_zero, sub_self] at t
      simpa only [zero_sub, t] using
        eff_prism_sub (0 : Row B X Y j) (signed (!o) (prefixRow a x))
    rw [eff_prism, eff_insert_signed, p, z]
    simp only [Pi.neg_apply, ih]
    simp only [Pi.neg_apply, signed, eff_prism, len, axis_step, Bool.not_not,
      LinearMap.neg_apply, map_sub]
    abel

theorem eff_K_signed (o : Bool) (x : Rows B X Y) :
    eff_K (fun i => signed o (x i)) = fun i => -signed (!o) (eff_K x i) := by
  funext i j w
  simp only [eff_K, eff_insert_signed, eff_prism_signed, Pi.neg_apply, signed, Pi.sub_apply, map_sub]
  abel

theorem eff_K_total (o : Bool) (x : Rows B X Y) :
    eff_K (GLCAmitsurWord.total o x) = fun i => eff_K (hor x) i - signed (!o) (eff_K x i) := by
  have z : eff_K (hor x) = eff_K (GLCAmitsurWord.total o x) - eff_K (fun i => signed o (x i)) := by
    have b : hor x = GLCAmitsurWord.total o x - (fun i => signed o (x i)) := by
      funext i; exact (add_sub_cancel_right (hor x i) (signed o (x i))).symm
    conv_lhs => rw [b]
    funext i
    simp only [eff_K, Pi.sub_apply, eff_prism_sub, eff_insert_sub]
    abel
  rw [eff_K_signed] at z
  rw [eq_sub_iff_add_eq] at z
  rw [← z]
  funext i; exact (sub_eq_add_neg _ _).symm

theorem eff_total_contract (o : Bool) (x : Rows B X Y)
    (a : i ⟶ j) (w : Word j k) :
    GLCAmitsurWord.total (!o) (eff_K x) i k (cons a w) + eff_K (GLCAmitsurWord.total o x) i k (cons a w) =
      post (tensorMap B (inc B Y) k) (x i k (cons a w)) := by
  rw [eff_K_total]
  simp only [GLCAmitsurWord.total, Pi.add_apply, Pi.sub_apply]
  rw [← eff_contract x a w]
  abel

theorem eff_total_vertex (o : Bool) (x : Rows B X Y) (i : SimplexCategory) :
    GLCAmitsurWord.total (!o) (eff_K x) i i (nil i) + eff_K (GLCAmitsurWord.total o x) i i (nil i) = post (tensorMap B (inc B Y) i) (x i i (nil i)) -
      post (unitAt B (big B Y) i) (x ⦋0⦌ ⦋0⦌ (nil _)) := by
  rw [eff_K_total, ← eff_vertex x i]
  simp [GLCAmitsurWord.total, hor, front, rest]

theorem eff_insert_fits {d : ℤ} {x : Row B X Y l} (h : Fits d x) (u : l ⟶ T i) :
    Fits (d-1) (eff_insertAt u x) := by
  intro j w m n e
  change x _ (cons u (raise w)) m n ≫ _ = _
  rw [h _ _ _ _ (by rw [len, len_raise]; omega), Limits.zero_comp]

theorem eff_prism_fits {d : ℤ} {x : Row B X Y i} (h : Fits d x) : Fits (d-1) (eff_prism x) := by
  intro j w m n e
  induction w generalizing d with
  | nil => exact eff_insert_fits h (tail _) _ _ _ _ e
  | cons a w ih =>
    rw [eff_prism, Pi.sub_apply, Pi.sub_apply, eff_insert_fits h _ _ _ _ _ e,
      ih (prefix_fits h a) (by rw [len] at e; omega), sub_zero]

theorem eff_K_fits {d : ℤ} {x : Rows B X Y} (h : ∀ i, Fits d (x i)) (i : SimplexCategory) :
    Fits (d-1) (eff_K x i) := by
  intro j w m n e
  simp only [eff_K, Pi.sub_apply, eff_insert_fits (h _) (head i) j w m n e,
    eff_prism_fits (h i) j w m n e, sub_zero]


def push (B : Type u) [CommRing B] [Algebra A B] (g : Y ⟶ Z) :
    Rows B X Y →ₗ[A] Rows B X Z where
  toFun x i j w := post (tensorMap B g j) (x i j w)
  map_add' x y := by funext i j w; exact map_add (post _) _ _
  map_smul' c x := by funext i j w; exact map_smul (post _) _ _

theorem eff_total (o : Bool) (x : Rows B X Y) :
    GLCAmitsurWord.total (!o) (eff_K x) + eff_K (GLCAmitsurWord.total o x) =
      push B (inc B Y) x - vertexL B (x ⦋0⦌ ⦋0⦌ (nil _)) := by
  funext i j w
  cases w with
  | nil i => exact eff_total_vertex o x i
  | cons a w =>
    rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
    change _ = _ - (0 : Entries _ _)
    rw [sub_zero]
    exact eff_total_contract o x a w

theorem eff_strict (x : Entries X Y) : eff_K (vertexL B x) = 0 := by
  have p {i j : SimplexCategory} (a : i ⟶ j) :
      prefixRow a (atVertices B x i) = 0 := by funext k w; rfl
  have z (i : SimplexCategory) : eff_prism (0 : Row B X Y i) = 0 := by
    have e := eff_prism_sub (0 : Row B X Y i) 0
    rwa [sub_zero,sub_self] at e
  change eff_K (atVertices B x) = _
  funext i j w
  have h {l : SimplexCategory} (u : l ⟶ T i) :
      eff_insertAt u (atVertices B x l) = 0 := by
    rw [eff_insertAt,p]
    funext j w
    exact map_zero (post _)
  cases w <;> simp only [eff_K,Pi.sub_apply,eff_prism,h,p,z,Pi.zero_apply,sub_zero]

end
end GLCAmitsurEfface
