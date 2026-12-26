import GLCAmitsurEffaceRows

/-! Relative cocycles modulo the strict vertex column. Passing to the quotient
of the enlarged target lowers the total degree by one. The source bound
terminates the recursion even for an unbounded nonnegative target. -/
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


def Relative (B : Type u) [CommRing B] [Algebra A B] (X Y : Complex A) (d : ℤ) : Prop :=
  ∀ (o : Bool) (x : Rows B X Y), Valid d x → ∀ a : Entries X Y,
    totalL o x = vertexL B a →
    ∃ (b : Entries X Y) (y : Rows B X Y), Supported d b ∧ Valid (d-1) y ∧
      x = vertexL B b + totalL (!o) y

variable [Module.FaithfullyFlat A B] {d : ℤ}

theorem descend_vertex (p : ∀ m, Module.Projective A (X.X m))
    (x : Rows B X Y) (a : Entries X (big B Y)) (ha : Supported d a)
    (h : push B (inc B Y) x = vertexL B a) :
    ∃ b : Entries X Y, Supported d b ∧ x = vertexL B b := by
  have hz : post (modOut B Y) a = 0 := by
    apply vertex_injective (B := B)
    rw [← push_vertex,← h,push_zero,map_zero]
  obtain ⟨b, hb, he⟩ := lift_entry p (inc B Y) a ha (by
    intro m n t
    apply (seq_exact B Y n _).mp
    exact congrArg (fun z : Entries X (smaller B Y) => (z m n).hom t) hz)
  refine ⟨b,hb,push_injective ?_⟩
  rw [h,push_vertex,he]

theorem lower (p : ∀ m, Module.Projective A (X.X m))
    (ih : Relative B X (smaller B Y) (d-1)) : Relative B X Y d := by
  intro o x hx a ha
  let k := eff_K x
  let a₀ := x ⦋0⦌ ⦋0⦌ (nil _)
  have hk : Valid (d-1) k := ⟨eff_K_normal hx.1,eff_K_fits hx.2⟩
  have h₀ : Supported d a₀ := by
    simpa only [len,Nat.cast_zero,sub_zero] using hx.2 ⦋0⦌ ⦋0⦌ (nil _)
  have he : totalL (!o) k = push B (inc B Y) x - vertexL B a₀ := by
    have e := eff_total o x
    change totalL (!o) k + eff_K (totalL o x) = _ at e
    rwa [ha,eff_strict,add_zero] at e
  let q := modOut B Y
  have hq : totalL (!o) (push B q k) = vertexL B (-(post q a₀)) := by
    rw [← push_total,he,map_sub,push_zero,push_vertex,zero_sub,map_neg]
  obtain ⟨b,z,hb,hz,hkq⟩ := ih (!o) _ (valid_push q hk) _ hq
  rw [Bool.not_not] at hkq
  obtain ⟨b',hb',eb⟩ := lift_entry p q b hb (fun _ n t => surj B Y n _)
  obtain ⟨z',hz',ez⟩ := lift_rows p q z hz (fun _ j _ _ n t => tensor_surj B Y j n _)
  let k' := k - vertexL B b' - totalL o z'
  have hk' : Valid (d-1) k' :=
    valid_sub (valid_sub hk (valid_vertex hb')) (by
      simpa only [sub_add_cancel] using valid_D o hz')
  have eq : push B q k' = 0 := by
    dsimp only [k']
    rw [map_sub,map_sub,push_vertex,push_total,eb,ez,hkq,add_sub_cancel_left,sub_self]
  obtain ⟨y,hy,ey⟩ := lift_rows p (inc B Y) k' hk' (by
    intro i j w m n t
    apply (tensor_exact B Y j n _).mp
    exact congrArg (fun a : Rows B X (smaller B Y) => (a i j w m n).hom t) eq)
  have hsum : Supported d (a₀ + vertical (!o) b') := by
    have h' : Supported d (vertical (!o) b') := by
      simpa only [sub_add_cancel] using vert_support (!o) hb'
    intro m n hn
    rw [Pi.add_apply,Pi.add_apply,h₀ m n hn,h' m n hn,add_zero]
  have e : push B (inc B Y) (x - totalL (!o) y) = vertexL B (a₀ + vertical (!o) b') := by
    rw [map_sub,push_total,ey]
    dsimp only [k']
    rw [map_sub,map_sub,he, show totalL (!o) (totalL o z') = 0 from total_sq o z',
      show totalL (!o) (vertexL B b') = vertexL B (vertical (!o) b') from vertex_total _ _,
      map_add]
    abel
  obtain ⟨c,hc,ec⟩ := descend_vertex p _ _ hsum e
  exact ⟨c,y,hc,hy,sub_eq_iff_eq_add.mp ec⟩

theorem relative (p : ∀ m, Module.Projective A (X.X m)) (N : ℕ)
    (bound : ∀ m, N < m → Limits.IsZero (X.X m)) (d : ℤ) : Relative B X Y d := by
  suffices ∀ n : ℕ, ∀ e : ℤ, (N:ℤ)+e < n → ∀ Z : Complex A, Relative B X Z e from
    this ((N+d).toNat+1) d (by omega) Y
  intro n
  induction n with
  | zero =>
    intro e h Z o x hx a ha
    have z : x = 0 := by
      funext i j w m n
      by_cases h' : N < m
      · exact (bound m h').eq_of_src _ _
      · exact hx.2 i j w m n (by omega)
    exact ⟨0,0,fun _ _ _ => rfl,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,
      by rw [z,map_zero,map_zero,add_zero]⟩
  | succ n ih =>
    intro e h Z
    exact lower p (ih (e-1) (by omega) _)

end
end GLCAmitsurEfface
