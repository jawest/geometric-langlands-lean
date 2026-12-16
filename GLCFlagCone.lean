import GLCRightComparison

/-!
# Coning a path flag

Append the full interval to a flag of paths. This commutes with joining
flags, and deleting the appended path recovers the original flag.
-/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right.Integration
open Corner
variable {n m l : ℕ}

section
variable {J : Type u} [LinearOrder J] {i j k : J}

def full (h : i ≤ j) : pt i ⟶ pt j where
  I := Set.Icc i j
  left := ⟨le_rfl,h⟩
  right := ⟨h,le_rfl⟩
  left_le _ h := h.1
  le_right _ h := h.2

private def append (a : (paths i j) _⦋m⦌) (r : Fin (m+2)) : pt i ⟶ pt j :=
  Fin.lastCases (full (SimplicialThickening.Path.le (a.obj 0))) a.obj r

private theorem append_old (a : (paths i j) _⦋m⦌) (r : Fin (m+1)) :
    append a r.castSucc = a.obj r := Fin.lastCases_castSucc r

private theorem append_last (a : (paths i j) _⦋m⦌) :
    append a (Fin.last _) = full (SimplicialThickening.Path.le (a.obj 0)) :=
  Fin.lastCases_last

def cap (a : (paths i j) _⦋m⦌) : (paths i j) _⦋m+1⦌ where
  obj := append a
  map {r s} f := by
    refine ⟨⟨?_⟩⟩
    have h := leOfHom f
    clear f
    induction s using Fin.lastCases with
    | last =>
      erw [append_last]
      exact fun x hx => ⟨(append a r).left_le _ hx,(append a r).le_right _ hx⟩
    | cast s =>
      induction r using Fin.lastCases with
      | last => exact (not_lt_of_ge h (Fin.castSucc_lt_last s)).elim
      | cast r =>
        rw [append_old, append_old]
        exact (a.map (homOfLE (show r ≤ s from h))).1.1
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem cap_end (a : (paths i j) _⦋m⦌) :
    ((cap a).obj (Fin.last (m+1))).I = Set.Icc i j :=
  congrArg (fun p => p.I) (append_last a)

theorem cap_old (a : (paths i j) _⦋m⦌) (r : Fin (m+1)) :
    (cap a).obj r.castSucc = a.obj r := append_old a r

theorem cap_join (a : (paths i j) _⦋m⦌) (b : (paths j k) _⦋m⦌) :
    cap (join a b) = join (cap a) (cap b) := by
  apply flags_ext
  intro r
  change (append (join a b) r).I = (append a r).I ∪ (append b r).I
  induction r using Fin.lastCases with
  | cast r => rw [append_old, append_old, append_old]; rfl
  | last =>
    erw [append_last, append_last, append_last]
    exact (Set.Icc_union_Icc_eq_Icc (SimplicialThickening.Path.le (a.obj 0))
      (SimplicialThickening.Path.le (b.obj 0))).symm

theorem cap_face (a : (paths i j) _⦋m+1⦌) (r : Fin (m+2)) :
    (paths i j).δ r.castSucc (cap a) = cap ((paths i j).δ r a) := by
  apply flags_ext
  intro x
  change (append a (r.castSucc.succAbove x)).I = (append ((paths i j).δ r a) x).I
  induction x using Fin.lastCases with
  | last =>
    erw [show r.castSucc.succAbove (Fin.last _) = Fin.last _ from by
      simp [Fin.succAbove, Fin.lt_def]; omega, append_last, append_last]
  | cast x =>
    rw [show r.castSucc.succAbove x.castSucc = (r.succAbove x).castSucc from by
      apply Fin.ext; unfold Fin.succAbove; split_ifs <;> simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ] at * <;> omega, append_old, append_old]
    rfl

theorem cap_drop (a : (paths i j) _⦋m⦌) :
    (paths i j).δ (Fin.last _) (cap a) = a := by
  apply flags_ext
  intro r
  change (append a ((Fin.last _).succAbove r)).I = _
  rw [Fin.succAbove_last, append_old]

end

abbrev Test (n m : ℕ) (M : Type v) :=
  ∀ i : V.{u} n, (leg i) _⦋m⦌ → M

variable {M : Type v}

def Good (f : Test.{u} n m M) : Prop :=
  ∀ (i j : V.{u} n) (a : (paths (old i) (old j)) _⦋m⦌) (b : (leg j) _⦋m⦌),
    f i (join a b) = f j b

def along (θ : ⦋l⦌ ⟶ ⦋n⦌) (f : Test.{u} n m M) : Test.{u} l m M :=
  fun i a => f (act θ i) ((push (act (extend θ)) (act_old θ i) (act_end θ)).app _ a)

def cone (f : Test.{u} n (m+1) M) : Test.{u} n m M := fun i a => f i (cap a)

def face (r : Fin (m+2)) (f : Test.{u} n m M) : Test.{u} n (m+1) M :=
  fun i a => f i ((leg i).δ r a)

theorem Good.along {f : Test.{u} n m M} (h : Good f) (θ : ⦋l⦌ ⟶ ⦋n⦌) :
    Good (along θ f) := by
  intro i j a b
  unfold Integration.along
  rw [push_join _ _ (act_old θ j), h]

theorem Good.cone {f : Test.{u} n (m+1) M} (h : Good f) : Good (cone f) := by
  intro i j a b
  unfold Integration.cone
  rw [cap_join, h]

theorem along_along {p : ℕ} (θ : ⦋l⦌ ⟶ ⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋p⦌) (f : Test.{u} p m M) :
    along θ (along ψ f) = along (θ ≫ ψ) f := by
  funext i a
  apply congrArg (f (act (θ ≫ ψ) i))
  apply flags_ext
  intro r
  rw [push_set, push_set, push_set, Set.image_image]
  change _ = act (extend (θ ≫ ψ)) '' _
  rw [extend_comp]
  rfl

theorem face_along (θ : ⦋l⦌ ⟶ ⦋n⦌) (r : Fin (m+2)) (f : Test.{u} n m M) :
    along θ (face r f) = face r (along θ f) := by
  funext i a
  exact congrArg (f (act θ i)) (congrFun ((push (act (extend θ)) (act_old θ i)
    (act_end θ)).naturality (SimplexCategory.δ r).op) a).symm

theorem cone_face (r : Fin (m+2)) (f : Test.{u} n (m+1) M) :
    cone (face r.castSucc f) = face r (cone f) := by
  funext i a
  exact congrArg (f i) (cap_face a r)

theorem cone_last (f : Test.{u} n m M) : cone (face (Fin.last _) f) = f := by
  funext i a
  exact congrArg (f i) (cap_drop a)

end GLCFoundations.CoherentNerve.Right.Integration
