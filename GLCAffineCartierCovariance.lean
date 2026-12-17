import GLCAffineCartierLeibniz

/-!
# Testing operator covariance on affine numerators

Both operators commute with multiplication by p-th powers. Agreement on
numerators therefore extends to local fractions on every open, including
for a pushforward carrying a change of coordinate.
-/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeHomUnique GLCSchemeModulePullback
namespace GLCAffineCartier.Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

section
variable {X Y : Scheme.{u}} {F G : X.Modules}

def Horizontal (D : SectionOp F) (E : SectionOp G) (a : F ⟶ G) : Prop :=
  ∀ (U : X.Opens) (x : Sec F U),
    a.val.app (op U) (D.app U x) = E.app U (a.val.app (op U) x)

def SectionOp.direct (D : SectionOp F) (g : X ⟶ Y) : SectionOp ((push g).obj F) where
  app U := D.app (g ⁻¹ᵁ U)
  res i x := D.res ((Opens.map g.base).map i) x

end

variable {R : Type u} [CommRing R] {p : ℕ} [NeZero p]
local notation "A" => Spec (CommRingCat.of R)

section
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
theorem numerator_square (b : tilde M ⟶ G) (hD : Powers p D) (hE : Powers p E)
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
  have u : IsUnit (StructureSheaf.toOpen R (V q) (d q ^ p)) := by rw [map_pow]; exact hu.pow _
  apply u.smul_left_cancel.mp
  have hz : StructureSheaf.toOpen R (V q) (d q ^ p) • s =
      numerator M (V q) (d q ^ (p - 1) • m q) := by
    rw [map_pow, ← Operator.raise p, fraction_smul M _ _ _ (hd q), ← map_pow]
    apply Subtype.ext
    funext t
    change algebraMap R (Localization.AtPrime t.1.asIdeal) (d q ^ (p - 1)) •
      LocalizedModule.mkLinearMap t.1.asIdeal.primeCompl M (m q) =
      LocalizedModule.mkLinearMap t.1.asIdeal.primeCompl M _
    rw [algebraMap_smul, map_smul]
  have lin (a : tilde M ⟶ G) (z : Sec (tilde M) (V q)) :
      a.val.app (op (V q)) (StructureSheaf.toOpen R (V q) (d q ^ p) • z) =
      StructureSheaf.toOpen R (V q) (d q ^ p) • a.val.app (op (V q)) z :=
    (a.val.app (op (V q))).hom.map_smul _ z
  rw [← lin b, ← hD (V q), ← hE (V q), ← lin a, hz]
  exact commute_res M D E a b (homOfLE (le_top : V q ≤ ⊤)) _ (h _)

theorem numerator_test (hD : Powers p D) (hE : Powers p E)
    (h : ∀ m, a.val.app (op ⊤) (D.app ⊤ (numerator M ⊤ m)) =
      E.app ⊤ (a.val.app (op ⊤) (numerator M ⊤ m))) :
    Horizontal D E a :=
  numerator_square M D E a a hD hE h

end

section
variable {G : (Spec (CommRingCat.of R)).Modules}

def SectionOp.scale (D : SectionOp G) (r : R) : SectionOp G where
  app U := {
    toFun := fun x => StructureSheaf.toOpen R U r • D.app U x
    map_zero' := by rw [map_zero, smul_zero]
    map_add' := by intro x y; rw [map_add, smul_add] }
  res := by
    intro U V i x
    change StructureSheaf.toOpen R V r • D.app V (G.val.map i.op x) = _
    rw [D.res]
    exact (G.val.map_smul i.op (StructureSheaf.toOpen R U r) (D.app U x)).symm

omit [NeZero p] in
theorem scale_power {D : SectionOp G} (h : Powers p D) (b : R) : Powers p (D.scale b) := by
  intro U a x
  change StructureSheaf.toOpen R U b • D.app U _ =
    StructureSheaf.toOpen R U (a ^ p) • StructureSheaf.toOpen R U b • D.app U x
  rw [h, smul_comm]

omit [NeZero p] in
theorem direct_power {S : Type u} [CommRing S] {N : (Spec (.of S)).Modules}
    {D : SectionOp N} (h : Powers p D) (φ : R →+* S) :
    Powers p (D.direct (Spec.map (CommRingCat.ofHom φ))) := by
  intro U a x
  let g := Spec.map (CommRingCat.ofHom φ)
  have he : g.app U (StructureSheaf.toOpen R U (a ^ p)) =
      StructureSheaf.toOpen S (g ⁻¹ᵁ U) (φ a ^ p) := by
    rw [← map_pow]
    exact CategoryTheory.congr_fun (StructureSheaf.toOpen_comp_comap φ U) _
  change D.app (g ⁻¹ᵁ U) (g.app U (StructureSheaf.toOpen R U (a ^ p)) • (show Sec N (g ⁻¹ᵁ U) from x)) =
    g.app U (StructureSheaf.toOpen R U (a ^ p)) • D.app (g ⁻¹ᵁ U) x
  rw [he, h]

end
end
end GLCAffineCartier.Regular
