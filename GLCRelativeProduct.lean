import GLCRelativeLoops

/-! The loop operation is read from a triangle with front edge x,
back edge y, long edge z. Fixing arbitrary representatives, existence
of that exact triangle is equivalent to addition on normalized H₁. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

private theorem normalize {N : SimplicialObject (ModuleCat.{u} k)}
    (x y z : basedEdges N) :
    (∃ t : N _⦋2⦌, (N.δ 0).hom t = y.val ∧ (N.δ 1).hom t = z.val ∧
      (N.δ 2).hom t = x.val) ↔ edgeClass N x + edgeClass N y = edgeClass N z := by
  let w := (N.σ 1).hom x.val
  have h : (N.δ 0).hom w = 0 := by
    have a : (N.δ 0).hom w = (N.σ 0).hom ((N.δ 0).hom x.val) :=
      congrArg (fun m => ModuleCat.Hom.hom m x.val)
        (N.δ_comp_σ_of_le (i:=(0 : Fin 2)) (j:=(0 : Fin 1)) (by decide))
    rw [a,show (N.δ 0).hom x.val = 0 from x.property.1,map_zero]
  have b : (N.δ 1).hom w = x.val :=
    congrArg (fun m => ModuleCat.Hom.hom m x.val) (N.δ_comp_σ_self (i:=(1 : Fin 2)))
  have c : (N.δ 2).hom w = x.val :=
    congrArg (fun m => ModuleCat.Hom.hom m x.val) (N.δ_comp_σ_succ (i:=(1 : Fin 2)))
  rw [add_comm (edgeClass N x),← eq_sub_iff_add_eq,← map_sub,edgeClass_eq_iff_triangle]
  constructor
  · rintro ⟨t,r,s,u⟩
    exact ⟨t-w,by rw [map_sub,r,h,sub_zero],by rw [map_sub,s,b]; rfl,
      by rw [map_sub,u,c,sub_self]⟩
  rintro ⟨t,r,s,u⟩
  change (N.δ 1).hom t = z.val - x.val at s
  exact ⟨t+w,by rw [map_add,r,h,add_zero],by rw [map_add,s,b,sub_add_cancel],
    by rw [map_add,u,c,zero_add]⟩

theorem product (x y z : Loops A X) : Triangle y z x ↔ cls x + cls y = cls z :=
  (triangle_iff y z x).trans (normalize (decode x) (decode y) (decode z))

theorem compose (x y : Loops A X) : ∃ z, Triangle y z x := by
  obtain ⟨z,e⟩ := onto (A:=A) (X:=X) (cls x + cls y)
  exact ⟨z,(product x y z).mpr e.symm⟩

def rel (A X : Ch k) : Setoid (Loops A X) where
  r := Based
  iseqv := by
    constructor
    · intro x; exact (based_iff x x).mpr rfl
    · intro x y h; exact (based_iff y x).mpr ((based_iff x y).mp h).symm
    · intro x y z h g
      exact (based_iff x z).mpr (((based_iff x y).mp h).trans ((based_iff y z).mp g))

abbrev Classes (A X : Ch k) := Quotient (rel A X)
abbrev name (x : Loops A X) : Classes A X := Quotient.mk (rel A X) x

def classify (A X : Ch k) : Classes A X ≃ mappingHomology k 1 A X := by
  let f : Classes A X → mappingHomology k 1 A X :=
    Quotient.lift cls (fun x y h => (based_iff x y).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact fun h => Quotient.sound ((based_iff x y).mpr h)
  intro t
  obtain ⟨x,e⟩ := onto t
  exact ⟨name x,e⟩

theorem classify_name (x : Loops A X) : classify A X (name x) = cls x := rfl

def concat (x y : Classes A X) : Classes A X :=
  (classify A X).symm (classify A X x + classify A X y)

theorem concat_iff (x y z : Loops A X) :
    concat (name x) (name y) = name z ↔ Triangle y z x := by
  rw [concat,Equiv.symm_apply_eq,product]
  rfl

end GLCFoundations.FilteredField.RightLoop
