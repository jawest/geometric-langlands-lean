import GLCProjectiveZeroOrder

/-! For a first-order additive operator, checking compatibility on numerators suffices even when functions and forms have different overlap maps. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry ModuleCat GLCAffineTildeHomUnique GLCAffineCartier.Regular TopologicalSpace
variable {R : Type u} [CommRing R]
local notation "A" => Spec (CommRingCat.of R)

private theorem cancel_order {T P Q : Type u} [CommRing T] [AddCommGroup P] [Module T P]
    [AddCommGroup Q] [Module T Q] (r : T) (hr : IsUnit r) (x : P)
    (D : P →+ P) (E : Q →+ Q) (a b : P →ₗ[T] Q)
    (hD : D (r • r • x) + r • r • D x = r • D (r • x) + r • D (r • x))
    (hE : E (r • r • a x) + r • r • E (a x) = r • E (r • a x) + r • E (r • a x))
    (h : b (D (r • x)) = E (a (r • x)))
    (h' : b (D (r • r • x)) = E (a (r • r • x))) :
    b (D x) = E (a x) := by
  have e := congrArg b hD
  simp only [map_add, map_smul, h, h'] at e
  exact hr.smul_left_cancel.mp (hr.smul_left_cancel.mp (add_left_cancel (e.trans hE.symm)))

variable (M : ModuleCat.{u} R) (D : SectionOp (tilde M))
  {G : (Spec (CommRingCat.of R)).Modules} (E : SectionOp G) (a : tilde M ⟶ G)
private theorem commute_res (b : tilde M ⟶ G) {U V : (A).Opens} (i : V ⟶ U) (s : Sec (tilde M) U)
    (h : b.val.app (op U) (D.app U s) = E.app U (a.val.app (op U) s)) :
    b.val.app (op V) (D.app V ((tilde M).val.map i.op s)) =
      E.app V (a.val.app (op V) ((tilde M).val.map i.op s)) := by
  rw [D.res, PresheafOfModules.naturality_apply, h,
    PresheafOfModules.naturality_apply, E.res]

private theorem fraction_smul (U : (A).Opens) (m : M) (d : R)
    (hd : ∀ q ∈ U, d ∈ (q : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    StructureSheaf.toOpen R U d • (show Sec (tilde M) U from Tilde.const M m d U hd) = numerator M U m := by
  apply Subtype.ext
  funext q
  change algebraMap R (Localization.AtPrime q.1.asIdeal) d •
    LocalizedModule.mk m ⟨d, hd q.1 q.2⟩ = LocalizedModule.mk m 1
  rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  exact ⟨1, by simp⟩

/-- The source and target restriction maps may use different frames. -/
theorem numerator_square (b : tilde M ⟶ G) (hD : FirstOrder (R := R) D) (hE : FirstOrder (R := R) E)
    (h : ∀ m, b.val.app (op ⊤) (D.app ⊤ (numerator M ⊤ m)) =
      E.app ⊤ (a.val.app (op ⊤) (numerator M ⊤ m))) :
    ∀ U (x : Sec (tilde M) U), b.val.app (op U) (D.app U x) = E.app U (a.val.app (op U) x) := by
  intro U x
  choose V hv i m d hd hs using fun q : U => Tilde.exists_const M U x q.1 q.2
  have hc : U ≤ iSup V := fun q hq => Opens.mem_iSup.mpr ⟨⟨q, hq⟩, hv ⟨q, hq⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj G)
    V U i hc _ _ (fun q => ?_)
  change G.val.map (i q).op (b.val.app (op U) (D.app U x)) =
    G.val.map (i q).op (E.app U (a.val.app (op U) x))
  rw [← PresheafOfModules.naturality_apply, ← D.res, ← E.res,
    ← PresheafOfModules.naturality_apply]
  let s : Sec (tilde M) (V q) := Tilde.const M (m q) (d q) (V q) (hd q)
  have e : (tilde M).val.map (i q).op x = s := (hs q).symm
  rw [e]
  have l : V q ⟶ PrimeSpectrum.basicOpen (d q) := homOfLE (fun z hz => hd q z hz)
  have hu : IsUnit (StructureSheaf.toOpen R (V q) (d q)) :=
    ((Spec.structureSheaf R).val.map l.op).hom.isUnit_map
      (StructureSheaf.isUnit_to_basicOpen_self R (d q))
  have local_eq (y : M) :
      b.val.app (op (V q)) (D.app _ (numerator M _ y)) =
      E.app _ (a.val.app (op (V q)) (numerator M _ y)) := by
    let j := homOfLE (show V q ≤ ⊤ from le_top)
    exact commute_res M D E a b j _ (h y)
  refine cancel_order _ hu s (D.app _) (E.app _) (a.val.app (op (V q))).hom
    (b.val.app (op (V q))).hom (hD (V q) (d q) s) (hE (V q) (d q) _) ?_ ?_
  all_goals
    rw [show StructureSheaf.toOpen R (V q) (d q) • s = numerator M _ (m q) from
      fraction_smul M _ _ _ (hd q)]
  · exact local_eq _
  · have e : StructureSheaf.toOpen R (V q) (d q) • numerator M (V q) (m q) =
        numerator M (V q) (d q • m q) := by
      apply Subtype.ext
      funext t
      change algebraMap R (Localization.AtPrime t.1.asIdeal) (d q) •
        LocalizedModule.mkLinearMap t.1.asIdeal.primeCompl M (m q) =
        LocalizedModule.mkLinearMap t.1.asIdeal.primeCompl M _
      rw [algebraMap_smul, map_smul]
    rw [e]
    exact local_eq _

end
end GLC1.ProjectiveLine.RegularDR
