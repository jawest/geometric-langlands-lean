import GLCSpanUnderHorn

/-! # The staircase cells for a relative cylinder

Over a first missing base simplex, the base parameter of a new
simplex is uniquely determined, even for a nonembedded cell.
-/
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Classical
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Cylinder
open PathExtension EndpointPath CoherentNerve CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under
variable {M E X : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

structure Cell (A : M.Subcomplex) (n : ℕ) where
  x : M _⦋n⦌
  out : x ∉ A.obj _
  small : ∀ {m : ℕ}, m < n → ∀ y : M _⦋m⦌, y ∈ A.obj _

variable {A : M.Subcomplex} (c : Cell A n)
namespace Cell

def atMap (θ : t.unop ⟶ ⦋n⦌) : M.obj t := M.map θ.op c.x

theorem restrict (θ : t.unop ⟶ ⦋n⦌) (φ : t ⟶ s) :
    M.map φ (c.atMap θ) = c.atMap (φ.unop ≫ θ) := by
  rw [atMap,atMap,op_comp,FunctorToTypes.map_comp_apply]
  rfl

theorem section_at {θ : t.unop ⟶ ⦋n⦌} (h : Function.Surjective θ.toOrderHom)
    (j : Fin (t.unop.len + 1)) :
    ∃ r : ⦋n⦌ ⟶ t.unop, r ≫ θ = 𝟙 _ ∧ r.toOrderHom (θ.toOrderHom j) = j := by
  have ex (i : Fin (n+1)) :
      ∃ l, θ.toOrderHom l = i ∧ (i = θ.toOrderHom j → l = j) := by
    by_cases hi : i = θ.toOrderHom j
    · exact ⟨j,hi.symm,fun _ => rfl⟩
    exact ⟨_,(h i).choose_spec,fun e => (hi e).elim⟩
  choose r hr er using ex
  have hm : Monotone r := by
    intro i j h
    obtain h|h := h.eq_or_lt
    · rw [h]
    by_contra! e
    have he := θ.toOrderHom.monotone e.le
    rw [hr,hr] at he
    exact not_le_of_gt h he
  exact ⟨SimplexCategory.Hom.mk ⟨r,hm⟩,by ext i : 3; exact hr i,er _ rfl⟩

theorem fresh (θ : t.unop ⟶ ⦋n⦌) :
    c.atMap θ ∉ A.obj t ↔ Function.Surjective θ.toOrderHom := by
  constructor
  · intro h j
    by_contra hn
    apply h
    cases n with
    | zero => exact (hn ⟨0,Subsingleton.elim (α := Fin 1) _ _⟩).elim
    | succ n =>
      let f := SimplexCategory.factor_δ (arr θ) j
      have e : f ≫ SimplexCategory.δ j = θ :=
        SimplexCategory.factor_δ_spec (arr θ) j (fun i u => hn ⟨i,u⟩)
      rw [atMap,← e,op_comp,FunctorToTypes.map_comp_apply]
      exact A.map f.op (c.small (Nat.lt_succ_self _) _)
  intro h he
  obtain ⟨r,hr,_⟩ := section_at h 0
  have u := A.map r.op he
  change M.map r.op (c.atMap θ) ∈ A.obj _ at u
  rw [atMap,← FunctorToTypes.map_comp_apply,← op_comp,hr,op_id,FunctorToTypes.map_id_apply] at u
  exact c.out u

theorem unique {θ ψ : t.unop ⟶ ⦋n⦌} (h : c.atMap θ ∉ A.obj t)
    (e : c.atMap θ = c.atMap ψ) : θ = ψ := by
  ext j : 3
  obtain ⟨r,hr,u⟩ := section_at ((c.fresh θ).mp h) j
  have a := congrArg (M.map r.op) e
  rw [atMap,atMap,← FunctorToTypes.map_comp_apply,← op_comp,hr,op_id,
    FunctorToTypes.map_id_apply,← FunctorToTypes.map_comp_apply,← op_comp] at a
  have b : c.atMap (t := op ⦋n⦌) (r ≫ ψ) ∉ A.obj _ := by rw [atMap,← a]; exact c.out
  letI := SimplexCategory.epi_iff_surjective.mpr ((c.fresh _).mp b)
  have h' := congrArg (fun q : ⦋n⦌ ⟶ ⦋n⦌ => q.toOrderHom (θ.toOrderHom j))
    (SimplexCategory.eq_id_of_epi (r ≫ ψ))
  change ψ.toOrderHom (r.toOrderHom (θ.toOrderHom j)) = θ.toOrderHom j at h'
  rw [u] at h'
  exact h'.symm

end Cell

namespace Stair
variable (k : Fin (n+1))

def row (j : Fin (n+2)) : Fin (n+1) :=
  ⟨if j.val ≤ k.val then j.val else j.val-1,by split <;> omega⟩

def bit (j : Fin (n+2)) : Fin 2 := if j.val ≤ k.val then 0 else 1

def coord : ⦋n+1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨row k,by
  intro i j h; simp only [row,Fin.mk_le_mk]; split <;> split <;> omega⟩

def time : ⦋n+1⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨bit k,by
  intro i j h; change bit k i ≤ bit k j; unfold bit; split <;> split <;> omega⟩

theorem inject {r l : Fin (n+2)}
    (a : row k r = row k l) (b : bit k r = bit k l) : r = l := by
  simp only [row,Fin.mk.injEq,bit] at a b
  split at a <;> split at a <;> simp_all only [↓reduceIte] <;> omega

theorem miss (θ : t.unop ⟶ ⦋n+1⦌) :
    (SSet.stdSimplex.objEquiv.symm θ : (Δ[n+1] : SSet.{u}).obj t) ∈
        Λ[n+1,k.castSucc].obj t ↔
      ¬(Function.Surjective (θ ≫ coord k).toOrderHom ∧
        ∃ j, bit k (θ.toOrderHom j) = 1 ∧ row k (θ.toOrderHom j) = k) := by
  change Set.range θ.toOrderHom ∪ {k.castSucc} ≠ Set.univ ↔ _
  rw [ne_eq,Set.eq_univ_iff_forall]
  apply not_congr
  constructor
  · intro h
    constructor
    · intro i
      change Fin (n+1) at i
      let l : Fin (n+2) := if i < k then i.castSucc else i.succ
      have ne : l ≠ k.castSucc := by unfold l; rw [Ne,Fin.ext_iff]; simp only [Fin.coe_castSucc]; split <;> simp only [Fin.coe_castSucc,Fin.val_succ] <;> omega
      obtain ⟨j,hj⟩ := (h l).resolve_right ne
      refine ⟨j,?_⟩
      change row k (θ.toOrderHom j) = i
      rw [hj]
      ext; simp only [l,row]; split <;> simp only [Fin.coe_castSucc,Fin.val_succ]; all_goals split <;> omega
    obtain ⟨j,hj⟩ := (h k.succ).resolve_right (show k.succ ≠ k.castSucc by simp [Fin.ext_iff])
    refine ⟨j,?_⟩
    rw [hj]
    simp [row,bit]
  rintro ⟨h,j,hj,ej⟩ i
  by_cases he : i = k.castSucc
  · exact .inr he
  left
  change Fin (n+2) at i
  by_cases ei : row k i = k
  · exact ⟨j,inject k (ej.trans ei.symm) (by
      rw [hj,bit,if_neg]; intro h; apply he; ext; simpa [row,h] using congrArg Fin.val ei)⟩
  obtain ⟨l,hl⟩ := h (row k i)
  change row k (θ.toOrderHom l) = row k i at hl
  refine ⟨l,?_⟩
  simp only [row,Fin.ext_iff] at hl ei
  simp only [Ne,Fin.ext_iff,Fin.coe_castSucc] at he
  split at hl <;> split at hl <;> split at ei <;> omega
end Stair
end GLCFoundations.Cylinder
