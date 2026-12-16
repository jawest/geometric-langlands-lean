import GLCFlagSwitch
/-!
# Two levels of compatibility for the flag switch

The switch respects prefix identifications and ordinal maps, both for
the input flag and for the flag of indices. These identities give an
actual compatible family to which a simplicial retraction can be applied.
-/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right.Prism
open Corner
variable {n m d l : ℕ} {i i' : V.{u} n} {j j' : V.{u} m} {K L : SSet.{u}}

abbrev send (θ : ⦋m⦌ ⟶ ⦋n⦌) (b : (leg j) _⦋d⦌) :=
  (push (act (extend θ)) (act_old θ j) (act_end θ)).app (op ⦋d⦌) b

theorem has_send (θ : ⦋m⦌ ⟶ ⦋n⦌) (b : (leg j) _⦋d⦌) (r : V.{u} d) (x : V.{u} n) :
    Has (send θ b) r x ↔ ∃ y, Has b r y ∧ act θ y = x := by
  unfold Has send
  rw [push_set]
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨y,rfl⟩|rfl := casesPt p
    · rw [act_old] at e
      exact ⟨y,hp,ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down e))⟩
    rw [act_end] at e
    exact (old_ne _ e.symm).elim
  rintro ⟨y,h,rfl⟩
  exact ⟨_,h,act_old _ _⟩

theorem send_switch (θ : ⦋n⦌ ⟶ ⦋l⦌) (a : (leg i) _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌) :
    send θ (switch a t b) = switch (send θ a) t b := by
  apply has_ext
  intro r x
  rw [has_send, has_switch, Take, has_send, show cut (send θ a) = _ from cut_push θ a]
  constructor
  · rintro ⟨y,h,rfl⟩
    rcases (has_switch ..).mp h with rfl|⟨p,hp,rfl⟩|⟨e,h⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨_,hp,rfl⟩)
    exact .inr (.inr ⟨e,_,h,rfl⟩)
  rintro (rfl | ⟨p,hp,rfl⟩ | ⟨e,y,hy,rfl⟩)
  · exact ⟨_,(has_switch ..).mpr (.inl rfl),rfl⟩
  · exact ⟨_,(has_switch ..).mpr (.inr (.inl ⟨_,hp,rfl⟩)),rfl⟩
  exact ⟨_,(has_switch ..).mpr (.inr (.inr ⟨e,hy⟩)),rfl⟩

theorem switch_send (θ : ⦋m⦌ ⟶ ⦋l⦌) (a : (leg i) _⦋l⦌) (t : Time l) (b : (leg j) _⦋d⦌) :
    switch ((leg i).map θ.op a) (θ ≫ t) b = switch a t (send θ b) := by
  apply has_ext
  intro r x
  rw [has_switch, has_switch, Take, Take, show cut (send θ b) = _ from cut_push θ b]
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  simp only [has_send]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨_,hp,rfl⟩,rfl⟩
  rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact ⟨_,hp,rfl⟩

theorem switch_map (a : (leg i) _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌) (θ : ⦋l⦌ ⟶ ⦋d⦌) :
    switch a t ((leg j).map θ.op b) = (leg i).map θ.op (switch a t b) := by
  apply has_ext
  intro r x
  exact (has_switch ..).trans (has_switch a t b (act θ r) x).symm

private theorem agree_peak (z : Family K n) (a : (leg i) _⦋d⦌) (b : (leg i') _⦋d⦌)
    (h : cut a = cut b)
    (e : ∀ r x, act (cut b) (first _) < x → (Has a r x ↔ Has b r x)) :
    (z.maps i).app _ a = (z.maps i').app _ b := by
  have ha := cut_mem a (first _)
  rw [h] at ha
  apply agree z a b _ ha (cut_mem b (first _))
  intro r x hx
  rcases hx.eq_or_lt with rfl|hl
  · exact iff_of_true (grows a (Fin.zero_le r.down) ha)
      (grows b (Fin.zero_le r.down) (cut_mem b (first _)))
  exact e r x hl

theorem outer_prefix (z : Family K n) (p : (paths (old i) (old i')) _⦋m⦌)
    (a : (leg i') _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌) :
    (z.maps i).app _ (switch (join p a) t b) = (z.maps i').app _ (switch a t b) := by
  apply agree_peak z _ _ (by rw [cut_switch, cut_switch, cut_join])
  intro r x hx
  rw [cut_switch] at hx
  have hi : i ≤ i' := show old i ≤ old i' from SimplicialThickening.Path.le (p.obj 0)
  have h : i' < x := lt_of_le_of_lt (le_cut a (act (cut b) (first _)) (a.obj _).left) hx
  have he (s : V.{u} m) : Has (join p a) s x ↔ Has a s x := by
    refine ⟨?_,fun w => .inr w⟩
    rintro (w|w)
    · exact (not_le_of_gt h ((p.obj _).le_right _ w)).elim
    exact w
  rw [has_switch, has_switch, Take, Take, cut_join, he,
    or_iff_right (hi.trans_lt h).ne', or_iff_right h.ne']

theorem inner_prefix (z : Family K n) (a : (leg i) _⦋m⦌) (t : Time m)
    (p : (paths (old j) (old j')) _⦋d⦌) (b : (leg j') _⦋d⦌) :
    (z.maps i).app _ (switch a t (join p b)) = (z.maps i).app _ (switch a t b) := by
  apply agree_peak z _ _ (by rw [cut_switch, cut_switch, cut_join])
  intro r x hx
  rw [cut_switch] at hx
  rw [has_switch, has_switch, Take, Take, cut_join]
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases hy with hy|hy
    · have hy' : y ≤ j' := (p.obj _).le_right _ hy
      exact (not_le_of_gt hx ((act (cut a)).monotone
        (hy'.trans (le_cut b (first _) (b.obj _).left)))).elim
    exact ⟨_,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,.inr hy,rfl⟩

def sample (z : Family K n) (a : (leg i) _⦋m⦌) (t : Time m) : Family K m where
  maps j := {
    app s b := (z.maps i).app s (switch (d := s.unop.len) a t b)
    naturality := by
      intro r s θ
      funext b
      exact (congrArg ((z.maps i).app s) (switch_map (d := r.unop.len) a t b (arr θ.unop))).trans
        (congrFun ((z.maps i).naturality θ) _) }
  prepend _ _ s p b := inner_prefix (d := s.unop.len) z a t p b

theorem sample_start (z : Family K n) (a : (leg i) _⦋m⦌) :
    sample z a (SimplexCategory.const _ _ 0) = Family.reindex (cut a) z := by
  apply Family.ext
  funext j
  apply NatTrans.ext
  funext s b
  change (z.maps i).app _ (switch (d := s.unop.len) a (SimplexCategory.const _ _ 0) b) = (z.maps _).app _ (send (d := s.unop.len) (cut a) b)
  apply agree_peak z _ _ (by rw [cut_switch]; exact (cut_push _ _).symm)
  intro r x hx
  rw [show cut (send (d := s.unop.len) (cut a) b) = _ from cut_push _ _] at hx
  have h : i < x := lt_of_le_of_lt (le_cut a (act (arr (cut b)) (first _)) (a.obj _).left) hx
  rw [has_switch, Take, or_iff_right h.ne', has_send, or_iff_left]
  exact fun e => (show (0 : Fin 2) ≠ 1 by decide) e.1

theorem sample_end (z : Family K n) (a : (leg i) _⦋m⦌) :
    sample z a (SimplexCategory.const _ _ 1) =
      (embed K).app (op ⦋m⦌) ((z.maps i).app _ a) := by
  apply Family.ext
  funext j
  apply NatTrans.ext
  funext s b
  refine Eq.trans ?_ (congrFun ((z.maps i).naturality (cut b).op) a)
  apply congrArg ((z.maps i).app s)
  apply has_ext (m := s.unop.len)
  intro r x
  rw [has_switch]
  exact ⟨bounds,fun h => .inr (.inr ⟨rfl,h⟩)⟩

theorem sample_embed (x : K _⦋n⦌) (a : (leg i) _⦋m⦌) (t : Time m) :
    sample ((embed K).app _ x) a t = (embed K).app _ (K.map (cut a).op x) := by
  apply Family.ext
  funext j
  apply NatTrans.ext
  funext s b
  change K.map (cut (switch (d := s.unop.len) a t b)).op x = K.map (cut b).op (K.map (cut a).op x)
  rw [cut_switch, op_comp, FunctorToTypes.map_comp_apply]

end GLCFoundations.CoherentNerve.Right.Prism
