import GLCAmitsurBarObstruction

/-! Simultaneous normalized ternary choices. Only the three-skeleton is used. -/
open CategoryTheory Simplicial
namespace GLCAmitsurBarObstruction
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurBarCycles
  GLCAmitsurBarClass GLCAmitsurBarScalar GLCAmitsurBarRetract GLCAmitsurNaturalityTriple
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {D E : SimplexCategory ⥤ Complex A} (R : Actions B D) (S : Actions B E)
variable {i j k l : SimplexCategory} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l)

variable (x : Family D E) (hx : coordinates x ∈ compatible R S)

theorem unit₀ : defect x.binary (𝟙 j) b c = 0 := by
  funext m n
  simp [defect, x.left]
  rw [Category.id_comp, sub_self]

theorem unit₁ (c : j ⟶ l) : defect x.binary a (𝟙 j) c = 0 := by
  funext m n
  simp [defect, x.left, x.right]
  rw [Category.comp_id, Category.id_comp, neg_add_cancel]

theorem unit₂ : defect x.binary a b (𝟙 k) = 0 := by
  funext m n
  simp [defect, x.right]
  rw [Category.comp_id, sub_self]

/-- One semilinear choice on every triple, relative to the entire given
two-skeleton. Each of the three degeneracies is fixed. -/
structure Ternary where
  fill : ∀ {i j k l} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l), Tetrahedron x.binary a b c
  scalar : ∀ {i j k l} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l),
    (fill a b c).hom ∈ along R S (a ≫ b ≫ c)
  first : ∀ {j k l} (b : j ⟶ k) (c : k ⟶ l), (fill (𝟙 j) b c).hom = 0
  mid : ∀ {i j l} (a : i ⟶ j) (c : j ⟶ l), (fill a (𝟙 j) c).hom = 0
  last : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), (fill a b (𝟙 k)).hom = 0

def zeroCell (h : defect x.binary a b c = 0) : Tetrahedron x.binary a b c where
  hom := 0
  zero := by intros; rfl
  comm := by intro q; rw [h]; simp [dThree]

def Pass (z : (scalarBar R S).homology 0) : Prop :=
  ∀ {i j k l : SimplexCategory} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l),
    obstruction R S a b c z = 0

theorem simultaneous : Pass R S (scalarClass R S x hx) ↔ Nonempty (Ternary R S x) := by
  classical
  constructor
  · intro h
    let t := fun {i j k l : SimplexCategory} (a : i ⟶ j) (b : j ⟶ k) (c : k ⟶ l) =>
      (zero_iff R S a b c x hx).mp (h a b c)
    refine ⟨⟨fun a b c => if hz : defect x.binary a b c = 0 then zeroCell a b c x hz
      else (t a b c).choose, ?_, ?_, ?_, ?_⟩⟩
    · intro i j k l a b c
      dsimp only
      split
      · exact Submodule.zero_mem _
      · exact (t a b c).choose_spec
    · intro j k l b c
      dsimp only
      rw [dif_pos (unit₀ b c x)]
      rfl
    · intro i j l a c
      dsimp only
      rw [dif_pos (unit₁ a x c)]
      rfl
    · intro i j k a b
      dsimp only
      rw [dif_pos (unit₂ a b x)]
      rfl
  · rintro ⟨u⟩ i j k l a b c
    exact (zero_iff R S a b c x hx).mpr ⟨u.fill a b c, u.scalar a b c⟩

theorem representative (z : (scalarBar R S).homology 0) :
    ∃ (y : Family D E) (hy : coordinates y ∈ compatible R S),
      scalarClass R S y hy = z := by
  obtain ⟨v,hv⟩ :=
    (ModuleCat.epi_iff_surjective (segment (scalarBar R S)).moduleCatHomologyπ).mp inferInstance
      ((hIso (scalarBar R S)).hom z)
  obtain ⟨y,hy⟩ := (familyEquiv R S).surjective v
  refine ⟨y.val, y.property, ?_⟩
  unfold scalarClass
  change scalarCycle R S y.val y.property = _ at hy
  rw [hy,hv]
  exact congrArg (fun f : (scalarBar R S).homology 0 ⟶ (scalarBar R S).homology 0 => f z)
    (hIso (scalarBar R S)).hom_inv_id

def Extends (z : (scalarBar R S).homology 0) : Prop :=
  ∃ (y : Family D E) (hy : coordinates y ∈ compatible R S),
    scalarClass R S y hy = z ∧ Nonempty (Ternary R S y)

/-- A failure at any one triple rules out every representative. -/
theorem extends_iff (z : (scalarBar R S).homology 0) :
    Extends R S z ↔ Pass R S z := by
  constructor
  · rintro ⟨y,hy,rfl,e⟩
    exact (simultaneous R S y hy).mpr e
  · intro p
    obtain ⟨y,hy,h⟩ := representative R S z
    exact ⟨y,hy,h,(simultaneous R S y hy).mp (h.symm ▸ p)⟩

end
end GLCAmitsurBarObstruction
