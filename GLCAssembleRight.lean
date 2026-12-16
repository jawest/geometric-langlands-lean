import GLCAssembleGlued

/-! # Boundary lifts pass to right mapping spaces with specified endpoints -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open Right (space initial tip)
open Lifting (right_last right_face initial_face)

theorem covers_edge {p : X ⟶ Y} (h : Covers p) (x y : X _⦋0⦌)
    (z : Y _⦋1⦌) (l : Y.δ 1 z = p.app _ x) (r : Y.δ 0 z = p.app _ y) :
    ∃ e, X.δ 1 e = x ∧ X.δ 0 e = y ∧ p.app _ e = z := by
  let w : Shell X 0 := ⟨Fin.cases y (fun _ => x),trivial⟩
  have e : (w.map p).Matches z := by
    intro j; fin_cases j
    · exact r
    exact l
  obtain ⟨u,t,s⟩ := h.lift w z e
  exact ⟨u,t 1,t 0,s⟩

variable {x y : X _⦋0⦌} (w : Shell (space x y) n)

def lastFaces : Fin (n+3) → X _⦋n+1⦌ :=
  Fin.lastCases (X.map (down (n+1)).op x) (fun j => (w.face j).val)

theorem last_old (j : Fin (n+2)) : lastFaces w j.castSucc = (w.face j).val := by
  simp [lastFaces]
theorem last_fixed : lastFaces w (Fin.last _) = X.map (down (n+1)).op x := by
  simp [lastFaces]

theorem target_zero (z : (space x y) _⦋0⦌) : X.δ 0 z.val = y := by
  have e : tip 0 = SimplexCategory.δ 0 := by ext i : 3; fin_cases i; rfl
  exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op z.val) e.symm).trans z.property.2

theorem start_zero (z : (space x y) _⦋0⦌) : X.δ 1 z.val = x := by
  have e : down 0 = 𝟙 _ := by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _
  have t := right_last z
  rw [e,op_id,FunctorToTypes.map_id_apply] at t
  exact t

def lastShell : Shell X (n+1) where
  face := lastFaces w
  compat := by
    intro a b e
    induction b using Fin.lastCases with
    | last =>
      change X.δ a (lastFaces w (Fin.last _)) = _
      rw [last_fixed,last_old,right_last]
      change X.map (SimplexCategory.δ a).op (X.map (down (n+1)).op x) = _
      rw [← FunctorToTypes.map_comp_apply,← op_comp]; rfl
    | cast b =>
      obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last (e.trans_lt (Fin.castSucc_lt_last b)).ne
      change X.δ a.castSucc (lastFaces w b.succ.castSucc) = _
      rw [last_old,last_old]
      cases n with
      | zero =>
        fin_cases a; fin_cases b
        exact (target_zero _).trans (target_zero _).symm
      | succ n =>
        rw [right_face,right_face]
        exact congrArg Subtype.val (w.compat a b (Fin.castSucc_le_castSucc_iff.mp e))

theorem Covers.right {p : X ⟶ Y} (h : Covers p) (x y : X _⦋0⦌) :
    Covers (Maps.act p x y) := by
  constructor
  · intro z
    obtain ⟨v,l,r,e⟩ := covers_edge h x y _ (start_zero z) (target_zero z)
    refine ⟨⟨v,?_,?_⟩,Subtype.ext e⟩
    · change X.map (Right.initial 0).op v = X.map (down 0).op x
      rw [initial_face,show down 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
        op_id,FunctorToTypes.map_id_apply]
      exact l
    erw [show tip 0 = SimplexCategory.δ 0 from by ext i : 3; fin_cases i; rfl]
    exact r
  intro n w z e
  have u : ((lastShell w).map p).Matches z.val := by
    intro j
    change Y.δ j z.val = p.app _ (lastFaces w j)
    induction j using Fin.lastCases with
    | last => rw [last_fixed,right_last,FunctorToTypes.naturality]
    | cast j =>
      rw [last_old,right_face]
      exact congrArg Subtype.val (e j)
  obtain ⟨a,ha,v⟩ := h.lift _ _ u
  have old (j : Fin (n+2)) : X.δ j.castSucc a = (w.face j).val :=
    (ha _).trans (last_old w j)
  refine ⟨⟨a,?_,?_⟩,?_,Subtype.ext v⟩
  · erw [initial_face]; exact (ha _).trans (last_fixed w)
  · have j : tip n ≫ SimplexCategory.δ (0 : Fin (n+2)).castSucc = tip (n+1) := by
      rw [← Lifting.extend_face]; ext t : 3; exact Right.extend_tip _
    change X.map (tip (n+1)).op a = y
    rw [← j,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg (X.map (tip n).op) (old 0)).trans (w.face 0).property.2
  intro j
  apply Subtype.ext
  rw [← right_face]
  exact old j

end GLCFoundations.CoherentNerve.Cocones.Assembly
