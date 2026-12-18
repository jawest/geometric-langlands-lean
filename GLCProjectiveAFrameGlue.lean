import GLCProjectiveAFrameSpan

/-! Glue lifts of 1 by correcting their difference in the square-zero ideal. Only the second open needs to be trivializing. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.AFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => DualNumber k[X]
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])
local notation "ι₀" => fiber k
variable {M : (Spec (CommRingCat.of (DualNumber k[X]))).Modules}
  (r : (pull (fiber k)).obj M ≅ 𝒪 (Spec (CommRingCat.of k[X])))

abbrev rest {U V : (T).Opens} (h : V ≤ U) (m : Sec M U) : Sec M V :=
  M.val.map (homOfLE h).op m

theorem adjust (U V : (T).Opens) (e : (pull V.ι).obj M ≅ 𝒪 V.toScheme)
    (x : Sec M U) (y : Sec M V) (hx : value r U x = 1) (hy : value r V y = 1) :
    ∃ x' : Sec M U, ∃ y' : Sec M V, value r U x' = 1 ∧ value r V y' = 1 ∧
      rest (show U ⊓ V ≤ U from inf_le_left) x' = rest inf_le_right y' := by
  let l : U ⊓ V ≤ U := inf_le_left
  let t : U ⊓ V ≤ V := inf_le_right
  have h := value_res r t y hy
  obtain ⟨z,hz⟩ := (local_basis r V e _ t _ h).2 (rest l x - rest t y)
  change z • rest t y = rest l x - rest t y at hz
  have z0 : reduceOn _ z = 0 := by
    have g := congrArg (value r _) hz
    rw [value_smul, value_sub, value_res r l x hx, value_res r t y hy, mul_one, sub_self] at g
    exact g
  obtain ⟨a,b,ha,hb,hab⟩ := decompose U V z z0
  refine ⟨x - a • x, y - b • y, ?_, ?_, ?_⟩
  · rw [value_sub, value_smul, hx, ha, zero_mul, sub_zero]
  · rw [value_sub, value_smul, hy, hb, zero_mul, sub_zero]
  · have za : reduceOn _ (cut l a) = 0 := by rw [drop_cut, ha, map_zero]
    have eq : cut l a • rest l x = cut l a • rest t y := by
      rw [← sub_eq_zero, ← smul_sub, ← hz, ← mul_smul, square_zero _ _ _ za z0, zero_smul]
    rw [← hab, sub_smul, ← eq] at hz
    unfold rest
    rw [map_sub, map_sub, M.val.map_smul, M.val.map_smul]
    change rest l x - cut l a • rest l x = rest t y - cut t b • rest t y
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm, ← hz, sub_self]

theorem enlarge (U V : (T).Opens) (e : (pull V.ι).obj M ≅ 𝒪 V.toScheme)
    (x : Sec M U) (hx : value r U x = 1) : ∃ z : Sec M (U ⊔ V), value r _ z = 1 := by
  obtain ⟨m,hm⟩ := local_lift r V e
  obtain ⟨a,b,ha,hb,h⟩ := adjust r U V e x m hx hm
  let D : Bool → (T).Opens := fun t => if t then V else U
  let inc : ∀ t, D t ⟶ U ⊔ V := fun t => homOfLE (by cases t; exact le_sup_left; exact le_sup_right)
  have cov : U ⊔ V ≤ iSup D := sup_le (le_iSup D false) (le_iSup D true)
  let s : ∀ t, Sec M (D t) := fun t => by cases t; exact a; exact b
  have hc : TopCat.Presheaf.IsCompatible (Cohomology.underlying M).val D s := by
    intro l n
    cases l <;> cases n
    · rfl
    · exact h
    · have t := congrArg (M.val.map (homOfLE (inf_comm V U).le).op) h.symm
      unfold rest at t
      rw [GLCAffineCartier.Forms.Patches.twice, GLCAffineCartier.Forms.Patches.twice] at t
      exact t
    · rfl
  obtain ⟨z,hz,_⟩ := TopCat.Sheaf.existsUnique_gluing' (Cohomology.underlying M) D _ inc cov s hc
  let N := (push ι₀).obj (𝒪 R)
  refine ⟨z,TopCat.Sheaf.eq_of_locally_eq' (Cohomology.underlying N) D _ inc cov
    (value r _ z) (1 : Γ(R,ι₀ ⁻¹ᵁ (U ⊔ V))) ?_⟩
  intro t
  change N.val.map (inc t).op ((leg ι₀ r).val.app _ z) = _
  rw [← PresheafOfModules.naturality_apply, show M.val.map (inc t).op z = s t from hz t]
  refine Eq.trans ?_ (map_one ((R).presheaf.map ((Opens.map (ι₀).base).map (inc t)).op).hom).symm
  cases t
  · exact ha
  · exact hb

theorem lifted (L : LocallyLine M) : ∃ z : Sec M ⊤, value r ⊤ z = 1 := by
  letI : NoetherianSpace T := noetherian
  let S := {U : (T).Opens | ∃ z : Sec M U, value r U z = 1}
  have ne : S.Nonempty := by
    let p : PrimeSpectrum k[X] := ⟨⊥,Ideal.bot_prime⟩
    obtain ⟨U,_,⟨e⟩⟩ := L ((ι₀).base p)
    exact ⟨U, local_lift r U e⟩
  obtain ⟨U,hU,hmax⟩ := wellFounded_gt.has_min _ ne
  obtain ⟨x,hx⟩ := hU
  have et : U = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨V,hz,⟨e⟩⟩ := L z
    exact (eq_of_le_of_not_lt le_sup_left (hmax _ (enlarge r U V e x hx))).ge (Or.inr hz)
  subst U
  exact ⟨x,hx⟩

end
end GLC1.ProjectiveLine.AFrame
