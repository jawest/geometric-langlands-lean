import GLCAmitsurWordComplex

/-! Strict maps include by scalar extension at every vertex, with all
positive columns zero. Evaluate at [0] on generators and discard its
coefficient by a unital linear functional to get the inverse. -/
open CategoryTheory Simplicial
namespace GLCAmitsurWord
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

variable (ε : B →ₗ[A] A)

def atVertices (B : Type u) [CommRing B] [Algebra A B] (x : Entries X Y) : Rows B X Y
  | i, _, nil _ => post (unitAt B Y i) x
  | _, _, cons _ _ => 0

def vertexL (B : Type u) [CommRing B] [Algebra A B] : Entries X Y →ₗ[A] Rows B X Y where
  toFun := atVertices B
  map_add' x y := by funext i j w; cases w <;> simp [atVertices]
  map_smul' c x := by funext i j w; cases w <;> simp [atVertices]

def baseL : Rows B X Y →ₗ[A] Entries X Y where
  toFun x := post (leaveLin ε Y) (x ⦋0⦌ ⦋0⦌ (nil _))
  map_add' _ _ := map_add (post (leaveLin ε Y)) _ _
  map_smul' _ _ := map_smul (post (leaveLin ε Y)) _ _

theorem base_vertex (hε : ε 1 = 1) (x : Entries X Y) :
    baseL ε (atVertices B x) = x := by
  funext m n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change (ε 1 • (1 : A)) • x m n y = x m n y
  rw [hε, one_smul, one_smul]

theorem base_total (o : Bool) (x : Rows B X Y) :
    baseL ε (total o x) = vertical o (baseL ε x) := by
  simp [baseL, total, hor, front, rest, signed, axis, len, vert_post]

theorem vertex_total (o : Bool) (x : Entries X Y) :
    total o (atVertices B x) = atVertices B (vertical o x) := by
  have z (i j k : SimplexCategory) (a : i ⟶ j) (w : Word j k) :
      prefixRow a (atVertices B x i) k w = 0 := rfl
  have p {i j : SimplexCategory} (a : i ⟶ j) :
      prefixRow a (atVertices B x i) = 0 := by funext k w; exact z _ _ _ a w
  funext i j w
  cases w with
  | nil => simp [total, hor, signed, axis, len, rest, front, atVertices, vert_post]
  | cons a w =>
    simp only [total, hor, signed, Pi.sub_apply, Pi.add_apply, atVertices, front,
      rest, p, rest_zero, Pi.zero_apply, map_zero, sub_zero, add_zero]
    cases w with
    | cons => simp [atVertices, merge]
    | nil =>
      rw [merge, sub_eq_zero]
      funext m n
      change x m n ≫ gen B Y _ n = (x m n ≫ gen B Y _ n) ≫ ((diagramOf B Y).map a).f n
      rw [Category.assoc, gen_op]

theorem vertex_ok {x : Entries X Y} {d : ℤ} (h : Supported d x) :
    Admissible d (extendRows (atVertices B x)) := by
  apply extend_ok
  · intro i j w z; cases z <;> rfl
  · intro i j w m n e
    cases w with
    | cons => rfl
    | nil =>
      simp only [len, Nat.cast_zero, sub_zero] at e
      change x m n ≫ _ = _
      rw [h m n e, Limits.zero_comp]

def into (B : Type u) [CommRing B] [Algebra A B] (d : ℤ) :
    strictPart X Y d →ₗ[A] productPart B X Y d :=
  (extendL.comp (vertexL B)).restrict (fun _ h => vertex_ok h)

def out (d : ℤ) : productPart B X Y d →ₗ[A] strictPart X Y d :=
  ((baseL ε).comp readL).restrict (by
    intro f h m n e
    change readRows f ⦋0⦌ ⦋0⦌ (nil _) m n ≫ _ = _
    have r := (read_ok (d := d) (f := f) h).2 ⦋0⦌ ⦋0⦌ (nil _) m n
    rw [r (by simpa only [len, Nat.cast_zero, sub_zero] using e), Limits.zero_comp])

variable (X Y)
def inclusion (B : Type u) [CommRing B] [Algebra A B] :
    strictHom X Y ⟶ productHom B X Y where
  f d := ModuleCat.ofHom (into B d)
  comm' := by
    intro d e he
    change d+1 = e at he
    subst e
    rw [show (strictHom X Y).d d (d+1) = ModuleCat.ofHom (strictStep X Y d) from
      CochainComplex.of_d _ _ _ _, show (productHom B X Y).d d (d+1) =
      ModuleCat.ofHom (productStep B X Y d) from CochainComplex.of_d _ _ _ _]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change mapD (oddD d) (extendRows (atVertices B x.val)) =
      extendRows (atVertices B (vertical (oddD d) x.val))
    rw [mapD, read_extend, vertex_total]

def projection : productHom B X Y ⟶ strictHom X Y where
  f d := ModuleCat.ofHom (out ε d)
  comm' := by
    intro d e he
    change d+1 = e at he
    subst e
    rw [show (strictHom X Y).d d (d+1) = ModuleCat.ofHom (strictStep X Y d) from
      CochainComplex.of_d _ _ _ _, show (productHom B X Y).d d (d+1) =
      ModuleCat.ofHom (productStep B X Y d) from CochainComplex.of_d _ _ _ _]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change vertical (oddD d) (baseL ε (readRows x.val)) =
      baseL ε (readRows (mapD (oddD d) x.val))
    rw [mapD, read_extend, base_total]

theorem retract (hε : ε 1 = 1) : inclusion X Y B ≫ projection X Y ε = 𝟙 (strictHom X Y) := by
  apply HomologicalComplex.hom_ext
  intro d
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change baseL ε (readRows (extendRows (atVertices B x.val))) = x.val
  rw [read_extend, base_vertex ε hε]

theorem residual_eq (f : Maps B X Y) :
    residual ε f = extendRows (atVertices B (baseL ε (readRows f))) := by
  funext i j w m n
  cases w with
  | cons => simp [residual, extendRows, atVertices, prolong_zero]
  | nil =>
    simp only [residual, extendRows, atVertices, baseL, LinearMap.coe_mk, AddHom.coe_mk,
      post, HomologicalComplex.comp_f, comp, Category.assoc]

def stepBack (d e : ℤ) (h : (ComplexShape.up ℤ).Rel e d) :
    (productHom B X Y).X d ⟶ (productHom B X Y).X e := ModuleCat.ofHom (down ε d e h)

theorem null_formula (hε : ε 1 = 1) :
    Homotopy.nullHomotopicMap' (C := productHom B X Y) (D := productHom B X Y)
      (stepBack X Y ε) = 𝟙 (productHom B X Y) - projection X Y ε ≫ inclusion X Y B := by
  apply HomologicalComplex.hom_ext
  intro d
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, d = t+1 := ⟨d-1, by omega⟩
  rw [Homotopy.nullHomotopicMap'_f
    (show (ComplexShape.up ℤ).Rel t (t+1) from rfl)
    (show (ComplexShape.up ℤ).Rel (t+1) (t+1+1) from rfl)]
  have q (e : ℤ) : (productHom B X Y).d e (e+1) = ModuleCat.ofHom (productStep B X Y e) :=
    CochainComplex.of_d _ _ _ _
  rw [q, q]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change mapK ε (mapD (oddD (t+1)) x.val) + mapD (oddD t) (mapK ε x.val) =
    x.val - extendRows (atVertices B (baseL ε (readRows x.val)))
  have h : Admissible (t+1) x.val := x.property
  have z := homotopy ε hε (oddD (t+1)) h.1
  rw [next_odd, Bool.not_not, residual_eq, add_comm] at z
  rw [next_odd]
  exact z

def equivalence (hε : ε 1 = 1) : HomotopyEquiv (strictHom X Y) (productHom B X Y) where
  hom := inclusion X Y B
  inv := projection X Y ε
  homotopyHomInvId := Homotopy.ofEq (retract X Y ε hε)
  homotopyInvHomId := by
    apply Homotopy.symm
    apply Homotopy.equivSubZero.invFun
    rw [← null_formula X Y ε hε]
    exact Homotopy.nullHomotopy' _

def cohomologyIso (hε : ε 1 = 1) (d : ℤ) :
    (strictHom X Y).homology d ≅ (productHom B X Y).homology d :=
  (equivalence X Y ε hε).toHomologyIso d

end
end GLCAmitsurWord
