import GLCAffineTildeHomUnique

/-! Local quotient sections for the affine mapping property (Stacks Project, Tag 01I7). -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
namespace GLCAffineTildeLocalQuotient
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

/-- The actual global sections, regarded as an R-module via constant sections. -/
abbrev globalRingMap (A : Type u) [CommRing A] :
    A →+* (Spec.structureSheaf A).val.obj (op (⊤ : Opens (PrimeSpectrum.Top A))) :=
  (StructureSheaf.toOpen A ⊤).hom

abbrev Global (G : (Spec (CommRingCat.of R)).Modules) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (globalRingMap R)).obj
    (G.val.obj (op (⊤ : (Spec (CommRingCat.of R)).Opens)))

variable {G : (Spec (CommRingCat.of R)).Modules} (a : M ⟶ Global G)

/-- The restriction of the specified global numerator to an open. -/
def localNumerator {G : (Spec (CommRingCat.of R)).Modules} (a : M ⟶ Global G) (U : (Spec (CommRingCat.of R)).Opens) (m : M) :
    ↑(G.val.obj (op U)) := by
  let i : U ⟶ (⊤ : (Spec (CommRingCat.of R)).Opens) := homOfLE le_top
  let v : ↑(Global G) := a.hom m
  exact (G.val.map i.op).hom v

theorem localNumerator_res {U V : (Spec (CommRingCat.of R)).Opens} (i : V ⟶ U) (m : M) :
    G.val.map i.op (localNumerator (G := G) a U m) = localNumerator (G := G) a V m := by
  dsimp only [localNumerator]
  let j : U ⟶ (⊤ : (Spec (CommRingCat.of R)).Opens) := homOfLE le_top
  change G.val.presheaf.map i.op (G.val.presheaf.map j.op (a m)) = _
  rw [← ConcreteCategory.comp_apply, ← G.val.presheaf.map_comp]
  rfl

/-- Constants from R act compatibly with restriction. -/
theorem restrict_scalar {U V : (Spec (CommRingCat.of R)).Opens} (i : V ⟶ U) (d : R)
    (s : G.val.obj (op U)) :
    G.val.map i.op (StructureSheaf.toOpen R U d • s) =
      StructureSheaf.toOpen R V d • G.val.map i.op s :=
  G.val.map_smul i.op (StructureSheaf.toOpen R U d) s

theorem localNumerator_smul (U : (Spec (CommRingCat.of R)).Opens) (d : R) (m : M) :
    localNumerator (G := G) a U (d • m) = StructureSheaf.toOpen R U d • localNumerator (G := G) a U m := by
  dsimp only [localNumerator]
  rw [map_smul]
  exact restrict_scalar (homOfLE le_top) d (a m)

theorem scalar_isUnit (U : (Spec (CommRingCat.of R)).Opens) (d : R) (hd : U ≤ PrimeSpectrum.basicOpen d) :
    IsUnit (StructureSheaf.toOpen R U d) :=
  (Spec.structureSheaf R).val.map (homOfLE hd).op |>.hom.isUnit_map
    (StructureSheaf.isUnit_to_basicOpen_self R d)

/-- The candidate image of m/d on an open where the denominator is a unit. -/
def quotient (U : (Spec (CommRingCat.of R)).Opens) (m : M) (d : R) (hd : U ≤ PrimeSpectrum.basicOpen d) :
    G.val.obj (op U) :=
  (↑((scalar_isUnit U d hd).unit⁻¹) : (Spec.structureSheaf R).val.obj (op U)) • localNumerator (G := G) a U m

theorem scalar_quotient (U : (Spec (CommRingCat.of R)).Opens) (m : M) (d : R)
    (hd : U ≤ PrimeSpectrum.basicOpen d) :
    StructureSheaf.toOpen R U d • quotient (G := G) a U m d hd = localNumerator (G := G) a U m := by
  let e := (scalar_isUnit U d hd).unit
  let v := localNumerator (G := G) a U m
  change StructureSheaf.toOpen R U d • (↑e⁻¹ : (Spec.structureSheaf R).val.obj (op U)) • v = v
  calc
    _ = (↑e : (Spec.structureSheaf R).val.obj (op U)) •
        (↑e⁻¹ : (Spec.structureSheaf R).val.obj (op U)) • v :=
      congrArg (fun r => r • (↑e⁻¹ : (Spec.structureSheaf R).val.obj (op U)) • v)
        (scalar_isUnit U d hd).unit_spec.symm
    _ = v := by rw [← mul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

theorem quotient_eq_iff (U : (Spec (CommRingCat.of R)).Opens) (m : M) (d : R)
    (hd : U ≤ PrimeSpectrum.basicOpen d) (s : G.val.obj (op U)) :
    quotient (G := G) a U m d hd = s ↔
      localNumerator (G := G) a U m = StructureSheaf.toOpen R U d • s := by
  rw [← scalar_quotient (G := G) a U m d hd, (scalar_isUnit U d hd).smul_left_cancel]

/-- The candidate image of a single fraction commutes with restriction. -/
theorem quotient_res {U V : (Spec (CommRingCat.of R)).Opens} (i : V ⟶ U) (m : M) (d : R)
    (hd : U ≤ PrimeSpectrum.basicOpen d) :
    G.val.map i.op (quotient (G := G) a U m d hd) = quotient (G := G) a V m d (i.le.trans hd) := by
  symm
  apply (quotient_eq_iff (G := G) a V m d _ _).2
  rw [← restrict_scalar i d, scalar_quotient, localNumerator_res]

/-- A globally divisible numerator needs no gluing. -/
theorem quotient_smul (U : (Spec (CommRingCat.of R)).Opens) (m : M) (d : R)
    (hd : U ≤ PrimeSpectrum.basicOpen d) :
    quotient (G := G) a U (d • m) d hd = localNumerator (G := G) a U m :=
  (quotient_eq_iff (G := G) a U (d • m) d hd _).2 (localNumerator_smul (G := G) a U d m)

end
end GLCAffineTildeLocalQuotient
