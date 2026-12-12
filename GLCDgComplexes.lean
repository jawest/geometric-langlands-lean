import GLCMappingComplex
import GLCFieldCohomologyModel

/-!
# The dg model of cochain complexes

The Hom objects are the actual scalar-linear mapping complexes. The
graded composition is bilinear, unital, associative, and satisfies the
signed Leibniz rule. Composition is written in categorical order:
`comp h f g` means first `f`, then `g`. Thus the sign in the Leibniz
rule is the degree of `g`, as in `d(g ∘ f) = d(g) ∘ f + (-1)^|g| g ∘ d(f)`.

No derived localization, nerve, or stable Ind construction is implicit
in this structure.
-/

open CategoryTheory
open CochainComplex.HomComplex

set_option warningAsError true

universe r v u w

namespace GLCFoundations

/-- A dg category presented by its graded bilinear composition maps.
Degree equalities make the transports in associativity and Leibniz explicit. -/
structure DgModel (R : Type r) [CommRing R] (X : Type u) where
  hom : X → X → CochainComplex (ModuleCat.{v} R) ℤ
  id : ∀ x, (hom x x).X 0
  comp : ∀ {x y z} {p q n : ℤ}, p + q = n →
    (hom x y).X p →ₗ[R] (hom y z).X q →ₗ[R] (hom x z).X n
  id_closed : ∀ x, ((hom x x).d 0 1).hom (id x) = 0
  id_comp : ∀ {x y} {p} (f : (hom x y).X p), comp (zero_add p) (id x) f = f
  comp_id : ∀ {x y} {p} (f : (hom x y).X p), comp (add_zero p) f (id y) = f
  assoc : ∀ {x y z t} {p q s pq qs pqs : ℤ}
    (f : (hom x y).X p) (g : (hom y z).X q) (h : (hom z t).X s)
    (hpq : p + q = pq) (hqs : q + s = qs) (hpqs : p + q + s = pqs),
      comp (show pq + s = pqs by omega) (comp hpq f g) h =
        comp (show p + qs = pqs by omega) f (comp hqs g h)
  leibniz : ∀ {x y z} {p q n : ℤ}
    (f : (hom x y).X p) (g : (hom y z).X q) (h : p + q = n),
      ((hom x z).d n (n + 1)).hom (comp h f g) =
        comp (show p + (q + 1) = n + 1 by omega) f (((hom y z).d q (q + 1)).hom g) +
          q.negOnePow • comp (show (p + 1) + q = n + 1 by omega)
            (((hom x y).d p (p + 1)).hom f) g

namespace DgModel

variable {R : Type r} [CommRing R] {X : Type u} {Y : Type w}

/-- Map objects and act on every Hom complex, preserving units and graded composition. -/
structure StrictFunctor (C : DgModel.{r, v, u} R X) (D : DgModel.{r, v, w} R Y) where
  obj : X → Y
  map : ∀ x y, C.hom x y ⟶ D.hom (obj x) (obj y)
  map_id : ∀ x, ((map x x).f 0).hom (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z} {p q n : ℤ} (h : p + q = n)
    (f : (C.hom x y).X p) (g : (C.hom y z).X q),
      ((map x z).f n).hom (C.comp h f g) =
        D.comp h (((map x y).f p).hom f) (((map y z).f q).hom g)

/-- Restrict the objects while retaining the full Hom complexes. -/
def restrict (D : DgModel.{r, v, w} R Y) (i : X → Y) : DgModel.{r, v, u} R X where
  hom x y := D.hom (i x) (i y)
  id x := D.id (i x)
  comp h := D.comp h
  id_closed x := D.id_closed (i x)
  id_comp := D.id_comp
  comp_id := D.comp_id
  assoc := D.assoc
  leibniz := D.leibniz

/-- The dg functor from a full object restriction, identity on each Hom complex. -/
def restrictInclusion (D : DgModel.{r, v, w} R Y) (i : X → Y) :
    StrictFunctor (D.restrict i) D where
  obj := i
  map x y := 𝟙 (D.hom (i x) (i y))
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem restrictInclusion_map_isIso (D : DgModel.{r, v, w} R Y) (i : X → Y) (x y : X) :
    IsIso ((D.restrictInclusion i).map x y) := by
  change IsIso (𝟙 (D.hom (i x) (i y)))
  infer_instance

end DgModel

section Linear

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [CommRing R] [Linear R A]
variable {F G K : CochainComplex A ℤ}

/-- Bilinear composition on Mathlib graded cochains, with the original degree convention. -/
def dgCochainComp {p q n : ℤ} (h : p + q = n) :
    Cochain F G p →ₗ[R] Cochain G K q →ₗ[R] Cochain F K n where
  toFun f :=
    { toFun := fun g => f.comp g h
      map_add' := fun g g' => Cochain.comp_add f g g' h
      map_smul' := fun r g => Cochain.comp_smul f r g h }
  map_add' f f' := by
    ext g : 1
    exact Cochain.add_comp f f' g h
  map_smul' r f := by
    ext g : 1
    exact Cochain.smul_comp r f g h

/-- The dg category of cochain complexes on an R-linear category. -/
def cochainDgModel : DgModel.{r, v, max u v} R (CochainComplex A ℤ) where
  hom := linearHomComplex R
  id F := Cochain.ofHom (𝟙 F)
  comp := dgCochainComp R
  id_closed F := by
    change δ 0 1 (Cochain.ofHom (𝟙 F)) = 0
    simp
  id_comp f := Cochain.id_comp f
  comp_id f := Cochain.comp_id f
  assoc f g h hpq hqs hpqs := Cochain.comp_assoc f g h hpq hqs hpqs
  leibniz f g h := δ_comp f g h _ _ _ rfl rfl rfl

/-- Degree-zero composition of cochains from chain maps agrees with chain-map composition. -/
theorem dgCochainComp_ofHom (f : F ⟶ G) (g : G ⟶ K) :
    dgCochainComp R (show (0 : ℤ) + 0 = 0 from rfl) (Cochain.ofHom f) (Cochain.ofHom g) =
      Cochain.ofHom (f ≫ g) := (Cochain.ofHom_comp f g).symm

end Linear

section SplitField

variable (k : Type u) [Field k]

private abbrev fieldGrading (k : Type u) [Field k] := ℤ → ModuleCat.{u} k
private abbrev fieldChForDg (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ

/-- The full dg model on the zero-differential complexes over a field. -/
def splitFieldDgModel : DgModel k (fieldGrading k) :=
  (cochainDgModel (A := ModuleCat.{u} k) k).restrict zeroDifferentialComplex

/-- The full inclusion of split field complexes, retaining the original Hom complexes. -/
def splitFieldDgInclusion :
    DgModel.StrictFunctor (splitFieldDgModel k) (cochainDgModel (A := ModuleCat.{u} k) k) :=
  (cochainDgModel (A := ModuleCat.{u} k) k).restrictInclusion zeroDifferentialComplex

theorem splitFieldDgInclusion_map_isIso (V W : fieldGrading k) :
    IsIso ((splitFieldDgInclusion k).map V W) :=
  DgModel.restrictInclusion_map_isIso
    (cochainDgModel (A := ModuleCat.{u} k) k) zeroDifferentialComplex V W

/-- Between two split complexes the mapping differential is zero, but all
graded components and their compositions are retained. -/
theorem splitFieldDgHom_d_eq_zero (V W : fieldGrading k) (p q : ℤ) :
    ((splitFieldDgModel k).hom V W).d p q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change δ p q z = 0
  apply Cochain.ext
  intro i j h
  simp [δ, zeroDifferentialComplex]

/-- The split inclusion reaches every object up to an actual chain homotopy equivalence. -/
noncomputable def splitFieldDgObjectHomotopyEquiv (K : fieldChForDg k) :
    HomotopyEquiv ((splitFieldDgInclusion k).obj (fun i => K.homology i)) K :=
  fieldCohomologyModelHomotopyEquiv K

/-- In particular its image contains a representative of every homotopy-category object
presented by a complex. -/
noncomputable def splitFieldDgObjectHomotopyIso (K : fieldChForDg k) :
    (HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).obj
      ((splitFieldDgInclusion k).obj (fun i => K.homology i)) ≅
    (HomotopyCategory.quotient (ModuleCat k) (ComplexShape.up ℤ)).obj K :=
  HomotopyCategory.isoOfHomotopyEquiv (splitFieldDgObjectHomotopyEquiv k K)

end SplitField

end GLCFoundations
