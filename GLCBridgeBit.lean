import GLCBridgeTrain
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}

theorem bump_inj {x y : V.{u} n} (e : bump x = bump y) : x = y :=
  ULift.ext _ _ (Fin.succ_injective _ (congrArg ULift.down e))

theorem first_ne (v : V.{u} n) : first _ ≠ bump v :=
  ne_of_lt (show first _ < bump v from Fin.succ_pos _)

theorem push_mem (θ : ⦋m⦌ ⟶ ⦋n⦌) {v : V.{u} m} (b : (link v).obj t)
    (l : Fin (t.unop.len+1)) (x : V.{u} n) :
    bump x ∈ ((Cell.pushed θ b).obj l).I ↔
      ∃ y, bump y ∈ (b.obj l).I ∧ act θ y = x := by
  change bump x ∈ act (Span.shift θ) '' (b.obj l).I ↔ _
  constructor
  · rintro ⟨z,hz,e⟩
    obtain rfl|⟨z,rfl⟩ := Span.split z
    · exact (first_ne x e).elim
    exact ⟨z,hz,bump_inj e⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,hy,rfl⟩

theorem high_mem {v w : V.{u} n} (b : (paths v w).obj t)
    (l : Fin (t.unop.len+1)) (x : V.{u} n) :
    bump x ∈ ((upPath b).obj l).I ↔ x ∈ (b.obj l).I := by
  change bump x ∈ bump '' (b.obj l).I ↔ _
  exact ⟨fun ⟨_,h,e⟩ => bump_inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩

def insert (i : V.{u} n) : link i ⊗ I ⟶ link (bump i) where
  app t z := {
    obj l := {
      I := ((start z.1).obj l).I ∪ {v | v = mid n ∧ z.2.down.toOrderHom l = 1}
      left := Or.inl ((start z.1).obj l).left
      right := Or.inl ((start z.1).obj l).right
      left_le := fun v h => Fin.zero_le v.down
      le_right := by
        rintro v (h|⟨rfl,_⟩)
        · exact ((start z.1).obj l).le_right _ h
        exact Fin.succ_le_succ_iff.mpr (Fin.zero_le (bump i).down) }
    map {l r} f := by
      refine ⟨⟨?_⟩⟩
      rintro v (h|⟨rfl,h⟩)
      · exact Or.inl (((start z.1).map f).1.1 h)
      exact Or.inr ⟨rfl,le_antisymm (Fin.le_last _) (h ▸ z.2.down.toOrderHom.monotone (leOfHom f))⟩
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }
  naturality _ _ _ := funext fun _ => flags_ext fun _ => rfl

abbrev ins (b : (link i).obj t) (r : I.obj t) := (insert i).app t (b,r)

theorem ins_mid (b : (link i).obj t) (r : I.obj t) (l : Fin (t.unop.len+1)) :
    mid n ∈ ((ins b r).obj l).I ↔ r.down.toOrderHom l = 1 := by
  change bump (first n.succ) ∈ ((start b).obj l).I ∨ (_ = _ ∧ _) ↔ _
  unfold start
  rw [push_mem]
  exact ⟨fun h => h.elim (fun ⟨y,_,e⟩ => (first_ne y e.symm).elim) And.right,fun h => Or.inr ⟨rfl,h⟩⟩

theorem ins_bump (b : (link i).obj t) (r : I.obj t) (l : Fin (t.unop.len+1)) (x : V.{u} n) :
    bump (bump x) ∈ ((ins b r).obj l).I ↔ bump x ∈ (b.obj l).I := by
  change bump (bump x) ∈ ((start b).obj l).I ∨ (bump (bump x) = mid n ∧ _) ↔ _
  unfold start
  rw [push_mem]
  constructor
  · rintro (⟨y,h,e⟩|⟨e,_⟩)
    · exact (bump_inj (x := y) e) ▸ h
    exact (first_ne x (bump_inj e.symm)).elim
  exact fun h => Or.inl ⟨x,h,rfl⟩


theorem link_ext {b c : (link i).obj t} (h : ∀ l x, bump x ∈ (b.obj l).I ↔ bump x ∈ (c.obj l).I) :
    b = c := by
  apply flags_ext
  intro l
  ext v
  obtain rfl|⟨x,rfl⟩ := Span.split v
  · exact iff_of_true (b.obj l).left (c.obj l).left
  exact h l x

theorem ins_ext {b c : (link (bump i)).obj t}
    (h : ∀ l, mid n ∈ (b.obj l).I ↔ mid n ∈ (c.obj l).I)
    (g : ∀ l x, bump (bump x) ∈ (b.obj l).I ↔ bump (bump x) ∈ (c.obj l).I) : b = c := by
  apply link_ext
  intro l v
  obtain rfl|⟨x,rfl⟩ := Span.split v
  · exact h l
  exact g l x

def erase (i : V.{u} n) : link (bump i) ⟶ link i :=
  Right.push (act (SimplexCategory.σ (0 : Fin (n+2)))) rfl
    (congrArg (fun f : ⦋n+1⦌ ⟶ ⦋n+1⦌ => act f (bump i))
      (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n+2)))))

theorem erase_mem (b : (link (bump i)).obj t) (l : Fin (t.unop.len+1)) (x : V.{u} n) :
    bump x ∈ (((erase i).app t b).obj l).I ↔ bump (bump x) ∈ (b.obj l).I := by
  have h (v : V.{u} (n+1)) : act (SimplexCategory.σ 0) (bump v) = v :=
    congrArg (fun f : ⦋n+1⦌ ⟶ ⦋n+1⦌ => act f v)
      (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n+2))))
  rw [erase,push_set]
  constructor
  · rintro ⟨z,hz,e⟩
    obtain rfl|⟨z,rfl⟩ := Span.split z
    · exact (first_ne x e).elim
    rw [h] at e
    exact e ▸ hz
  exact fun g => ⟨_,g,h _⟩

theorem recover (b : (link (bump i)).obj t) : ins ((erase i).app t b) (bit b) = b :=
  ins_ext (fun l => (ins_mid _ _ l).trans (bit_iff _ l))
    (fun l x => (ins_bump _ _ l x).trans (erase_mem _ l x))

theorem erase_ins (b : (link i).obj t) (r : I.obj t) : (erase i).app t (ins b r) = b :=
  link_ext fun l x => (erase_mem _ l x).trans (ins_bump _ _ l x)

theorem bit_ins (b : (link i).obj t) (r : I.obj t) : bit (ins b r) = r := by
  apply ULift.ext
  change (bit (ins b r)).down = arr r.down
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext l
  have h := (bit_iff (ins b r) l).trans (ins_mid b r l)
  change (bit (ins b r)).down.toOrderHom l = r.down.toOrderHom l
  exact (show ∀ x y : Fin 2, (x = 1 ↔ y = 1) → x = y from by decide) _ _ h

end GLCFoundations.Spaces.Bridge
