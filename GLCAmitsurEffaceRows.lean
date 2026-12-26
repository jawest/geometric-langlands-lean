import GLCAmitsurEffaceQuot

/-! Exact lifting on normalized word rows, before taking cohomology. -/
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


variable {d : ℤ}

def Valid (d : ℤ) (x : Rows B X Y) : Prop :=
  (∀ i, Normal (x i)) ∧ ∀ i, Fits d (x i)

theorem valid_sub {x y : Rows B X Y} (hx : Valid d x) (hy : Valid d y) : Valid d (x-y) := by
  constructor
  · intro i j w h
    simp only [Pi.sub_apply, hx.1 i h, hy.1 i h, sub_zero]
  · intro i j w m n h
    simp only [Pi.sub_apply, hx.2 i j w m n h, hy.2 i j w m n h, sub_zero]

theorem valid_D (o : Bool) {x : Rows B X Y} (hx : Valid d x) :
    Valid (d+1) (totalL o x) := ⟨total_normal o hx.1, total_fits o hx.2⟩

theorem valid_vertex {a : Entries X Y} (h : Supported d a) : Valid d (vertexL B a) := by
  have z := read_ok (vertex_ok (B := B) h)
  rw [read_extend] at z
  exact z

theorem valid_push (g : Y ⟶ Z) {x : Rows B X Y} (hx : Valid d x) :
    Valid d (push B g x) := by
  constructor
  · intro i j w h
    change post _ (x i j w) = _
    rw [hx.1 i h, map_zero]
  · intro i j w m n h
    change x i j w m n ≫ _ = _
    rw [hx.2 i j w m n h, Limits.zero_comp]

theorem push_total (g : Y ⟶ Z) (o : Bool) (x : Rows B X Y) :
    push B g (totalL o x) = totalL o (push B g x) := by
  have e (z : Rows B X Y) : push B g z = moveRows (𝟙 X) g z := by
    funext i j w m n
    simp [push,moveRows,moveRow,both,pre,post]
  rw [e,e]
  exact (move_total (𝟙 X) g o x).symm

theorem push_vertex (g : Y ⟶ Z) (a : Entries X Y) :
    push B g (vertexL B a) = vertexL B (post g a) := by
  funext i j w
  cases w with
  | cons => exact map_zero (post _)
  | nil i =>
    funext m n
    change (a m n ≫ (unitAt B Y i).f n) ≫ _ = (a m n ≫ g.f n) ≫ _
    rw [Category.assoc,Category.assoc]
    exact congrArg (a m n ≫ ·) (HomologicalComplex.congr_hom (tensor_unit g B i) n)

theorem lift_entry (p : ∀ m, Module.Projective A (X.X m))
    (f : Y ⟶ Z) (x : Entries X Z) (h : Supported d x)
    (r : ∀ m n t, (x m n).hom t ∈ LinearMap.range (f.f n).hom) :
    ∃ b : Entries X Y, Supported d b ∧ post f b = x := by
  have e (m n : ℕ) : ∃ a : X.X m ⟶ Y.X n, a ≫ f.f n = x m n := by
    letI := p m
    let u := (f.f n).hom
    obtain ⟨a, ha⟩ := Module.projective_lifting_property (LinearMap.rangeRestrict u)
      ((x m n).hom.codRestrict _ (r m n)) (by rintro ⟨_, t, rfl⟩; exact ⟨t,rfl⟩)
    refine ⟨ModuleCat.ofHom a, ModuleCat.hom_ext (LinearMap.ext fun t => ?_)⟩
    exact congrArg Subtype.val (DFunLike.congr_fun ha t)
  choose a ha using e
  refine ⟨fun m n => if (m : ℤ)+d=n then a m n else 0,
    fun m n hn => if_neg hn, ?_⟩
  funext m n
  change (if (m:ℤ)+d=n then a m n else 0) ≫ _ = _
  split
  · exact ha _ _
  · rename_i hn
    rw [Limits.zero_comp, h m n hn]

theorem lift_rows (p : ∀ m, Module.Projective A (X.X m))
    (g : Y ⟶ Z) (x : Rows B X Z) (h : Valid d x)
    (r : ∀ i j w m n t, (x i j w m n).hom t ∈ LinearMap.range ((tensorMap B g j).f n).hom) :
    ∃ y : Rows B X Y, Valid d y ∧ push B g y = x := by
  classical
  choose y hs hy using fun i j w =>
    lift_entry p (tensorMap B g j) (x i j w) (h.2 i j w) (r i j w)
  refine ⟨fun i j w => if Deg w then 0 else y i j w, ⟨?_,?_⟩, ?_⟩
  · intro i j w hw
    exact if_pos hw
  · intro i j w
    dsimp only
    by_cases e : Deg w
    · rw [if_pos e]; exact fun _ _ _ => rfl
    · rw [if_neg e]; exact hs _ _ _
  · funext i j w
    change post _ (if Deg w then 0 else y i j w) = _
    by_cases e : Deg w
    · rw [if_pos e, map_zero,h.1 i e]
    · rw [if_neg e]; exact hy _ _ _

variable [Module.FaithfullyFlat A B]

theorem push_injective : Function.Injective (push (X := X) B (inc B Y)) := by
  intro x y h
  funext i j w m n
  exact ModuleCat.hom_ext (LinearMap.ext fun t => tensor_inj B Y j n
    (congrArg (fun a : Rows B X (big B Y) => (a i j w m n).hom t) h))

theorem vertex_injective : Function.Injective (vertexL (X := X) (Y := Y) B) := by
  intro a b h
  funext m n
  exact ModuleCat.hom_ext (LinearMap.ext fun t => inj B Y n
    (congrArg (fun x : Rows B X Y => (x ⦋0⦌ ⦋0⦌ (nil _) m n).hom t) h))

theorem push_zero (x : Rows B X Y) :
    push B (modOut B Y) (push B (inc B Y) x) = 0 := by
  funext i j w m n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  exact (tensor_exact B Y j n).apply_apply_eq_zero ((x i j w m n).hom t)

end
end GLCAmitsurEfface
