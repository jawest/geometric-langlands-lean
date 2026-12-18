import GLCEnvelopeAxis
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}

variable {s t : Finset (Label X)} {a : Label X}

theorem bound (S : Stage X) : ∃ s, S ≤ coord X s := by
  obtain ⟨v,rfl⟩ := presentation S
  choose g e using fun w : VectorAt X => all_in (X := X) w.1 w.2
  exact ⟨v.sup g,(generated_le _ _).mpr (fun w h =>
    (coord X).monotone (Finset.le_sup (f := g) h) _ (e w))⟩

theorem on_coord (f : X ⟶ Y) (T : ∀ i, Submodule k (Y.X i))
    (hT : ∀ i j, ∀ x ∈ T i, (Y.d i j).hom x ∈ T j)
    (h : ∀ b ∈ s, (f.f (vector b).1).hom (vector b).2 ∈ T (vector b).1) :
    ∀ i, ∀ x ∈ (coord X s).W i, (f.f i).hom x ∈ T i := by
  intro i
  suffices (coord X s).W i ≤ (T i).comap (f.f i).hom from fun _ hx => this hx
  change (s.sup axis).W i ≤ _
  induction s using Finset.induction_on with
  | empty => exact bot_le
  | @insert b s hb ih =>
    rw [Finset.sup_insert]
    exact sup_le (fun x hx => on_axis b f T hT (h b (Finset.mem_insert_self _ _)) i x hx)
      (ih (fun _ e => h _ (Finset.mem_insert_of_mem e)))

theorem selected (a : Label X) (i : ℤ) (x : X.X i) :
    ((select a).f i).hom x ∈ (axis a).W i := by
  obtain ⟨s,e⟩ := all_in (X := X) i x
  refine on_coord (select a) _ (axis a).closed ?_ i x e
  intro b _
  rw [select_on]
  split
  next h => subst b; exact member _
  exact zero_mem _

def pick (a : Label X) : X ⟶ F X a := lift (axis a) (select a) (selected a)

theorem pick_slot (a : Label X) : pick a ≫ slot a = select a := lift_inc _ _ _

theorem diagonal (a : Label X) : slot a ≫ pick a = 𝟙 _ := by
  apply (cancel_mono (slot a)).mp
  rw [assoc,pick_slot,slot_select,if_pos rfl,id_comp]

theorem off {a b : Label X} (h : a ≠ b) : slot a ≫ pick b = 0 := by
  apply (cancel_mono (slot b)).mp
  rw [assoc,pick_slot,slot_select,if_neg h.symm,zero_comp]

theorem absent (e : a ∉ s) : inc (coord X s) ≫ select a = 0 := by
  have h := on_coord (s := s) (select a) (fun _ => ⊥) (by
    intro i j x hx
    rw [show x = 0 by simpa using hx,map_zero]
    exact zero_mem _) (by
      intro b hb
      rw [select_on,if_neg (show a ≠ b from fun g => e (g.symm ▸ hb))]
      exact zero_mem _)
  ext1 i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Submodule.mem_bot _).mp (h i x.val x.property)

theorem drop {S : Stage X} (l : S ≤ coord X s) (e : inc S ≫ select a = 0) :
    S ≤ coord X (s.erase a) := by
  let T := coord X (s.erase a)
  have h : ∀ b ∈ s, (((𝟙 X - select a) : X ⟶ X).f (vector b).1).hom (vector b).2 ∈
      T.W (vector b).1 := by
    intro b hb
    change (vector b).2 - ((select a).f (vector b).1).hom (vector b).2 ∈ _
    rw [select_on]
    split
    · rw [sub_self];exact zero_mem _
    next g =>
      rw [sub_zero]
      exact sub (Finset.mem_erase.mpr ⟨Ne.symm g,hb⟩) _ (member b)
  intro i x hx
  have u := on_coord _ T.W T.closed h i x (l i hx)
  have q : ((select a).f i).hom x = 0 :=
    congrArg (fun g : obj S ⟶ X => (g.f i).hom (⟨x,hx⟩ : (obj S).X i)) e
  change x - ((select a).f i).hom x ∈ T.W i at u
  rwa [q,sub_zero] at u

def support (X : Ch k) : Stage X →o Finset (Label X) where
  toFun S := (bound S).choose.filter (fun b => inc S ≫ select b ≠ 0)
  monotone' := by
    intro S T e b hb
    have u := (Finset.mem_filter.mp hb).2
    have p (V : Stage X) (l : S ≤ V) (h : inc V ≫ select b = 0) : False :=
      u (by rw [← incl_inc l,assoc,h,comp_zero])
    exact Finset.mem_filter.mpr ⟨Classical.byContradiction fun a => p _ (e.trans (bound T).choose_spec) (absent a),p T e⟩


theorem needed (S : Stage X) (a : Label X) :
    a ∈ support X S ↔ inc S ≫ select a ≠ 0 := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun e => Finset.mem_filter.mpr ⟨?_,e⟩⟩
  by_contra h
  apply e
  rw [← incl_inc (bound S).choose_spec,assoc,absent h,comp_zero]

theorem enlarge (S : Stage X) : S ≤ coord X (support X S) := by
  suffices ∀ n (s : Finset (Label X)), s.card = n → S ≤ coord X s → S ≤ coord X (support X S) by
    exact this _ _ rfl (bound S).choose_spec
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s e h
    by_cases a : s ≤ support X S
    · exact h.trans ((coord X).monotone a)
    obtain ⟨b,hb,u⟩ := Finset.not_subset.mp a
    rw [needed,not_ne_iff] at u
    exact ih _ ((Finset.card_erase_lt_of_mem hb).trans_eq e) _ rfl (drop h u)

theorem recover (s : Finset (Label X)) : support X (coord X s) = s := by
  ext a
  rw [needed]
  constructor
  · exact fun e => Classical.byContradiction (fun h => e (absent h))
  intro h e
  have z : slot a = 0 := by
    have g := congrArg (fun f => incl (sub h) ≫ f) e
    dsimp only at g
    rw [← assoc,incl_inc,comp_zero] at g
    change slot a ≫ select a = 0 at g
    rwa [slot_select,if_pos rfl] at g
  exact vector_ne a (congrArg (fun f : F X a ⟶ X =>
    (f.f (vector a).1).hom ⟨_,member a⟩) z)
end GLCFoundations.FiniteSubcomplex.Envelope
