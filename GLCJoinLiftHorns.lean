import GLCJoinLiftFaces

/-! # Relative horns in all positive dimensions, including dimension one -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

abbrev Kept (i : Fin (n+2)) := {j : Fin (n+2) // j ≠ i}

structure Horn (S : SSet.{u}) (i : Fin (n+2)) where
  face : Kept i → S _⦋n⦌
  compat : ∀ (j k : Kept i) {l : ℕ} (f g : ⦋l⦌ ⟶ ⦋n⦌),
    f ≫ SimplexCategory.δ j.val = g ≫ SimplexCategory.δ k.val →
      S.map f.op (face j) = S.map g.op (face k)

variable {i : Fin (n+2)}

def Horn.ofMap (a : (Λ[n+1,i] : SSet.{u}) ⟶ S) : Horn S i where
  face j := a.app _ (SSet.horn.face i j.val j.property)
  compat j k _ f g e := by
    have h : (Λ[n+1,i] : SSet.{u}).map f.op (SSet.horn.face i j.val j.property) =
        (Λ[n+1,i] : SSet.{u}).map g.op (SSet.horn.face i k.val k.property) := by
      apply Subtype.ext
      exact congrArg SSet.stdSimplex.objEquiv.symm e
    rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality,h]

def Horn.map (w : Horn S i) (f : S ⟶ K) : Horn K i where
  face j := f.app _ (w.face j)
  compat j k _ a b e := by rw [← FunctorToTypes.naturality,← FunctorToTypes.naturality,w.compat j k a b e]

def Horn.Matches (w : Horn S i) (x : S _⦋n+1⦌) := ∀ j : Kept i, S.δ j.val x = w.face j

def BeforeLast (f : S ⟶ K) : Prop :=
  ∀ {n : ℕ} {i : Fin (n+2)}, i < Fin.last (n+1) → ∀ (w : Horn S i) (y : K _⦋n+1⦌),
    (w.map f).Matches y → ∃ x, w.Matches x ∧ f.app _ x = y

theorem lift_horn {f : S ⟶ K} (h : ∀ (w : Horn S i) (y : K _⦋n+1⦌),
    (w.map f).Matches y → ∃ x, w.Matches x ∧ f.app _ x = y) :
    HasLiftingProperty (Λ[n+1,i]).ι f := by
  constructor
  intro a b sq
  obtain ⟨y,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  have e : ((Horn.ofMap a).map f).Matches y := fun j =>
    (congrFun (NatTrans.congr_app sq.w _) (SSet.horn.face i j.val j.property)).symm
  obtain ⟨x,u,v⟩ := h _ _ e
  refine ⟨⟨SSet.yonedaEquiv.symm x,?_,?_⟩⟩
  · apply SSet.horn.hom_ext
    exact fun j hj => u ⟨j,hj⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact v

theorem BeforeLast.horn {f : S ⟶ K} (h : BeforeLast f) (hi : i < Fin.last (n+1)) :
    HasLiftingProperty (Λ[n+1,i]).ι f := lift_horn (h hi)

theorem BeforeLast.source {f : S ⟶ K} (h : BeforeLast f) [SSet.Quasicategory K] :
    SSet.Quasicategory S := by
  apply SSet.quasicategory_of_filler
  intro n i a h₀ hn
  obtain ⟨y,e⟩ := ((Span.Under.Fan.read a).map f).fill h₀ hn
  obtain ⟨x,r,_⟩ := h hn (Horn.ofMap a) y (fun j => e _ j.property)
  exact ⟨x,fun j hj => r ⟨j,hj⟩⟩

theorem mono_both (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) [Mono f] [Mono g] : Mono (both f g) := by
  apply SimplexCategory.mono_iff_injective.mpr
  intro x y e
  change val (both f g) x = val (both f g) y at e
  rcases blocks (p := p) (n := n) x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases blocks (p := p) (n := n) y with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [both_front,both_front] at e
    exact congrArg (val (front p n)) ((SimplexCategory.mono_iff_injective.mp (inferInstance : Mono f))
      (Fin.ext (congrArg (@Fin.val (m+q+1+1)) e)))
  · rw [both_front,both_back] at e
    exact ((separated _ _).ne e).elim
  · rw [both_front,both_back] at e
    exact ((separated _ _).ne e.symm).elim
  rw [both_back,both_back] at e
  exact congrArg (val (back p n)) ((SimplexCategory.mono_iff_injective.mp (inferInstance : Mono g))
    (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))))

theorem mono_back (p n : ℕ) : Mono (back p n) := by
  apply SimplexCategory.mono_iff_injective.mpr
  exact fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem separate_pair {a b : Fin (n+2)} (h : a < b) :
    ∃ j k : Fin (n+1), a = j.castSucc ∧ b = k.succ ∧ j ≤ k := by
  obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (show a ≠ Fin.last _ from (h.trans_le (Fin.le_last _)).ne)
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show b ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) h).ne')
  exact ⟨j,k,rfl,rfl,Fin.castSucc_lt_succ_iff.mp h⟩

end GLCFoundations.CoherentNerve.Cocones.Lifting
