import GLCInnerHorn
import GLCMappingSSet
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Homotopy category of the coherent mapping nerve

Every coherent triangle supplies an edge in the relevant simplicial Hom.
Conversely, `withPath` constructs a triangle from a pair of short sides and
a mapping-space edge ending at their composite. These statements concern
the actual thickening used by Mathlib's `SimplicialNerve`.

For linear complexes, the Moore boundary criterion identifies the resulting
relations on edges with chain homotopy. The comparison out of `SSet.hoFunctor`
is an equivalence without any higher horn-filling assumption.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
open scoped ReflQuiver
set_option warningAsError true
noncomputable section
universe u v w w'

namespace GLCFoundations.CoherentNerve

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

private abbrev pt (i : Fin 3) : SimplicialThickening (ULift.{u} (Fin 3)) := ULift.up i

private def unitStep : edgePoint.{u} 0 ⟶ edgePoint.{u} 1 where
  I := Set.univ
  left_le i _ := show (0 : Fin 2) ≤ (i : ULift (Fin 2)).down from Fin.zero_le _
  le_right i _ := show (i : ULift (Fin 2)).down ≤ (1 : Fin 2) from Fin.le_last _

private abbrev sides (i : Fin 3) :=
  (SimplicialThickening.functorMap (SimplexCategory.δ i).toOrderHom.uliftMap
    (edgePoint.{u} 0) (edgePoint 1)).obj unitStep

private abbrev p01 : pt.{u} 0 ⟶ pt.{u} 1 := sides 2
private abbrev p12 : pt.{u} 1 ⟶ pt.{u} 2 := sides 0
private abbrev p02 : pt.{u} 0 ⟶ pt.{u} 2 := sides 1

private def refinePath : p02.{u} ⟶ (p01 ≫ p12) := by
  refine ⟨⟨?_⟩⟩
  rintro _ ⟨⟨i⟩, _, rfl⟩
  fin_cases i
  · exact Or.inl p01.left
  · exact Or.inr p12.right

variable (t : (SimplicialNerve C) _⦋2⦌)

private theorem side (i : Fin 3) :
    homEquiv' _ _ (arrow ((SimplicialNerve C).δ i t)) =
      (t.map _ _).app (op ⦋0⦌) ((nerveEquiv _).symm (sides i)) := by
  unfold homEquiv' arrow
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The inclusion of the direct path into the two-step path produces
an edge from the long arrow to the composite of the two short arrows. -/
def trianglePath : (sHom (t.obj (pt 0)) (t.obj (pt 2))) _⦋1⦌ :=
  (t.map _ _).app (op ⦋1⦌) (ComposableArrows.mk₁ refinePath)

private theorem endpoints {B : Type u} [Category.{u} B] {X Y : B}
    (f : X ⟶ Y) {S : SSet.{u}} (b : nerve B ⟶ S) :
    S.δ 1 (b.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      b.app (op ⦋0⦌) ((nerveEquiv _).symm X) ∧
    S.δ 0 (b.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      b.app (op ⦋0⦌) ((nerveEquiv _).symm Y) := by
  constructor
  · exact (congrFun (b.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (ComposableArrows.mk₁ f)).symm.trans (congrArg (b.app _) (ComposableArrows.ext₀ rfl))
  · exact (congrFun (b.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (ComposableArrows.mk₁ f)).symm.trans (congrArg (b.app _) (ComposableArrows.ext₀ rfl))

abbrev short01 : t.obj (pt 0) ⟶ t.obj (pt 1) := arrow ((SimplicialNerve C).δ 2 t)
abbrev short12 : t.obj (pt 1) ⟶ t.obj (pt 2) := arrow ((SimplicialNerve C).δ 0 t)
abbrev long02 : t.obj (pt 0) ⟶ t.obj (pt 2) := arrow ((SimplicialNerve C).δ 1 t)

theorem trianglePath_src :
    (sHom _ _).δ 1 (trianglePath t) = homEquiv' _ _ (long02 t) :=
  (endpoints refinePath (t.map (pt 0) (pt 2))).1.trans (side t 1).symm

private theorem vertex_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv' _ _ (f ≫ g) = (sHomComp X Y Z).app (op ⦋0⦌)
      (homEquiv' _ _ f, homEquiv' _ _ g) := by
  unfold homEquiv'
  rw [Equiv.trans_apply, eHomEquiv_comp]
  rfl

theorem trianglePath_tgt :
    (sHom _ _).δ 0 (trianglePath t) = homEquiv' _ _ (short01 t ≫ short12 t) := by
  have h₁ : homEquiv' _ _ (short01 t) = (t.map (pt 0) (pt 1)).app (op ⦋0⦌)
      ((nerveEquiv _).symm p01) := side t 2
  have h₂ : homEquiv' _ _ (short12 t) = (t.map (pt 1) (pt 2)).app (op ⦋0⦌)
      ((nerveEquiv _).symm p12) := side t 0
  rw [vertex_comp, h₁, h₂]
  refine (endpoints refinePath (t.map (pt 0) (pt 2))).2.trans ?_
  exact congrFun (NatTrans.congr_app (t.map_comp (pt 0) (pt 1) (pt 2)) (op ⦋0⦌))
    ((nerveEquiv _).symm p01, (nerveEquiv _).symm p12)

open SimplexCategory.Truncated SimplicialObject.Truncated SSet.Truncated
variable {D : Type w} [Category.{w'} D]

section Descent
variable {V : SSet.Truncated.{u} 2} (φ : SSet.OneTruncation₂ V ⥤q D)
  (hid : ∀ X, φ.map (𝟙rq X) = 𝟙 _)

private def free : Cat.FreeRefl (SSet.OneTruncation₂ V) ⥤ D :=
  CategoryTheory.Quotient.lift Cat.FreeReflRel (Paths.lift φ) (by
    intro x y f g h
    cases h
    rw [Paths.lift_toPath, Paths.lift_nil]
    exact hid _)

private def descend (hc : ∀ a : V _⦋2⦌₂,
    φ.map (ev02₂ a) = φ.map (ev01₂ a) ≫ φ.map (ev12₂ a)) :
    V.HomotopyCategory ⥤ D :=
  CategoryTheory.Quotient.lift HoRel₂ (free φ hid) (by
    rintro _ _ _ _ ⟨a⟩
    change (Paths.lift φ).map (ev02₂ a).toPath =
      (Paths.lift φ).map ((ev01₂ a).toPath.cons (ev12₂ a))
    rw [Paths.lift_toPath, Paths.lift_cons, Paths.lift_toPath]
    exact hc a)

end Descent

abbrev trunc (C : Type v) [Category.{u} C] [SimplicialCategory C] :=
  (SSet.truncation 2).obj (SimplicialNerve C)

abbrev Vert (C : Type v) [Category.{u} C] [SimplicialCategory C] :=
  SSet.OneTruncation₂ (trunc C)

def readObj (x : Vert C) : C := simplicialNerveVertices x

def read {x y : Vert C} (e : x ⟶ y) : readObj x ⟶ readObj y :=
  eqToHom (congrArg (readObj (C := C)) e.src_eq.symm) ≫ arrow e.edge ≫
    eqToHom (congrArg (readObj (C := C)) e.tgt_eq)

theorem read_id (x : Vert C) : read (𝟙rq x) = 𝟙 _ := by
  obtain ⟨X, rfl⟩ := (simplicialNerveVertices (C := C)).symm.surjective x
  change 𝟙 X ≫ (eHomEquiv SSet).symm (eId SSet X) ≫ 𝟙 X = 𝟙 X
  rw [← eHomEquiv_id, Equiv.symm_apply_apply, Category.comp_id, Category.id_comp]

theorem read01 : read (ev01₂ (V := trunc C) t) = short01 t := by
  change 𝟙 _ ≫ short01 t ≫ 𝟙 _ = short01 t
  simp

theorem read12 : read (ev12₂ (V := trunc C) t) = short12 t := by
  change 𝟙 _ ≫ short12 t ≫ 𝟙 _ = short12 t
  simp

theorem read02 : read (ev02₂ (V := trunc C) t) = long02 t := by
  change 𝟙 _ ≫ long02 t ≫ 𝟙 _ = long02 t
  simp

variable (F : C ⥤ D)
  (kill : ∀ {X Y : C} (f g : X ⟶ Y) (e : (sHom X Y) _⦋1⦌),
    (sHom X Y).δ 1 e = homEquiv' X Y f →
    (sHom X Y).δ 0 e = homEquiv' X Y g → F.map f = F.map g)

private def onEdges : Vert C ⥤q D where
  obj x := F.obj (readObj x)
  map e := F.map (read e)

include kill in
theorem relation : F.map (long02 t) = F.map (short01 t) ≫ F.map (short12 t) := by
  rw [← F.map_comp]
  exact kill _ _ (trianglePath t) (trianglePath_src t) (trianglePath_tgt t)

/-- A functor identifying the two ends of every mapping-space edge
descends along Mathlib's two path quotients. -/
def lift : SSet.hoFunctor.obj (SimplicialNerve C) ⥤ D :=
  descend (onEdges F) (by
    intro x
    change F.map (read (𝟙rq x)) = 𝟙 _
    rw [read_id, F.map_id]) (by
    intro a
    change F.map (read (ev02₂ a)) = F.map (read (ev01₂ a)) ≫ F.map (read (ev12₂ a))
    rw [read02, read01, read12]
    exact relation a F kill)

def quotient (C : Type v) [Category.{u} C] [SimplicialCategory C] :
    Paths (Vert C) ⥤ SSet.hoFunctor.obj (SimplicialNerve C) :=
  Cat.FreeRefl.quotientFunctor _ ⋙ SSet.Truncated.HomotopyCategory.quotientFunctor _

def vertex (X : C) : Vert C := simplicialNerveVertices.symm X

def qedge {X Y : C} (f : X ⟶ Y) : vertex X ⟶ vertex Y :=
  ⟨edge f, (simplicialNerveVertices (C := C)).injective rfl,
    (simplicialNerveVertices (C := C)).injective rfl⟩

theorem read_qedge {X Y : C} (f : X ⟶ Y) : read (qedge f) = f := by
  change 𝟙 X ≫ arrow (edge f) ≫ 𝟙 Y = f
  rw [arrow_edge, Category.id_comp]
  exact Category.comp_id f

abbrev obj (X : C) := (quotient C).obj (vertex X)

def gen {X Y : C} (f : X ⟶ Y) : obj X ⟶ obj Y :=
  (quotient C).map (qedge f).toPath

theorem lift_gen {X Y : C} (f : X ⟶ Y) : (lift F kill).map (gen f) = F.map f := by
  change (Paths.lift (onEdges F)).map (qedge f).toPath = _
  rw [Paths.lift_toPath]
  exact congrArg F.map (read_qedge f)

end GLCFoundations.CoherentNerve

namespace GLCFoundations

open CoherentNerve

variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
local notation "KQ" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

theorem homotopy_iff_mappingEdge {X Y : CochainComplex A ℤ} (f g : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := A) k
    Nonempty (Homotopy f g) ↔ ∃ e : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  letI := mappingSimplicialCategory (A := A) k
  have h := (vertexClass_eq_iff_homotopy k ((vertexHomEquiv k X Y).symm f)
    ((vertexHomEquiv k X Y).symm g)).symm
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, eq_comm (a := Moore.vertexClass _ _),
    Moore.vertexClass_eq_iff_edge] at h
  rw [mappingSimplicialCategory_vertex k X Y f, mappingSimplicialCategory_vertex k X Y g]
  exact h

/-- The comparison from the homotopy category of the actual coherent nerve
to the ordinary chain homotopy category. -/
def mappingHo : SSet.hoFunctor.obj (mappingNerve (A := A) k) ⥤
    HomotopyCategory A (ComplexShape.up ℤ) := by
  letI := mappingSimplicialCategory (A := A) k
  exact lift KQ (fun f g e h₁ h₀ => HomotopyCategory.eq_of_homotopy f g
    ((homotopy_iff_mappingEdge k f g).mpr ⟨e, h₁, h₀⟩).some)

theorem mappingHo_gen {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := A) k
    (mappingHo (A := A) k).map (gen f) = (KQ).map f := by
  letI := mappingSimplicialCategory (A := A) k
  exact lift_gen KQ (fun a b e h₁ h₀ => HomotopyCategory.eq_of_homotopy a b
    ((homotopy_iff_mappingEdge k a b).mpr ⟨e, h₁, h₀⟩).some) f

end GLCFoundations

namespace GLCFoundations.CoherentNerve

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

private abbrev T := SimplicialThickening (ULift.{u} (Fin 3))

open scoped Classical

-- A flag of paths gives a monotone binary sequence. Its value is 1
-- precisely when the corresponding path goes through the middle vertex.
private def cut {n : SimplexCategoryᵒᵖ} (z : (sHom (pt.{u} 0) (pt 2)).obj n) :
    n.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk {
    toFun := fun i => if ULift.up (1 : Fin 3) ∈ (z.obj i).I then 1 else 0
    monotone' := by
      intro i j hij
      dsimp only
      split
      next hi => rw [if_pos ((z.map (homOfLE hij)).1.1 hi)]
      next => exact Fin.zero_le _ }

private def interval : sHom (pt.{u} 0) (pt 2) ⟶ Δ[1] where
  app _ z := SSet.stdSimplex.objEquiv.symm (cut z)
  naturality _ _ _ := rfl

private theorem cut_long : cut ((nerveEquiv _).symm p02.{u}) = SimplexCategory.δ 1 := by
  ext i : 3
  change (if ULift.up (1 : Fin 3) ∈ p02.{u}.I then (1 : Fin 2) else 0) = _
  rw [if_neg]
  · fin_cases i
    rfl
  · rintro ⟨⟨j⟩, _, e⟩
    fin_cases j <;> contradiction

private theorem cut_comp {n : SimplexCategoryᵒᵖ}
    (x : (sHom (pt.{u} 0) (pt 1)).obj n) (y : (sHom (pt.{u} 1) (pt 2)).obj n) :
    cut ((sHomComp (pt 0) (pt 1) (pt 2)).app n (x, y)) =
      SimplexCategory.const n.unop ⦋0⦌ 0 ≫ SimplexCategory.δ 0 := by
  ext i : 3
  change (if ULift.up (1 : Fin 3) ∈ ((x.obj i) ≫ (y.obj i)).I then (1 : Fin 2) else 0) = _
  rw [if_pos (show ULift.up (1 : Fin 3) ∈ ((x.obj i) ≫ (y.obj i)).I from Or.inl (x.obj i).right)]
  rfl

section Change
variable (a : (SimplicialNerve C) _⦋2⦌)
  (u : sHom (pt.{u} 0) (pt 2) ⟶ sHom (a.obj (pt 0)) (a.obj (pt 2)))

-- Only the Hom from 0 to 2 changes. Composition through 1 must agree
-- with the old map, and every other composable pair contains a loop.
private def replace (i j : T.{u}) : sHom i j ⟶ sHom (a.obj i) (a.obj j) :=
  if h : i = pt 0 ∧ j = pt 2 then by
    obtain ⟨rfl, rfl⟩ := h
    exact u
  else a.map i j

private theorem replace_other {i j : T.{u}} (h : i = pt 0 → j ≠ pt 2) :
    replace a u i j = a.map i j := dif_neg (fun e => h e.1 e.2)

private theorem replace_main : replace a u (pt 0) (pt 2) = u := by
  unfold replace
  rw [dif_pos ⟨rfl, rfl⟩]

private theorem replace_id (i : T.{u}) :
    eId SSet i ≫ replace a u i i = eId SSet (a.obj i) := by
  rw [replace_other a u (by rintro rfl; exact fun h => nomatch h), a.map_id]

private theorem loop_eq {J : Type u} [LinearOrder J] (i : SimplicialThickening J)
    (n : SimplexCategoryᵒᵖ) (x : (sHom i i).obj n) :
    x = (eId SSet i).app n PUnit.unit := by
  refine CategoryTheory.Functor.ext (fun l => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  apply SimplicialThickening.hom_ext
  intro j
  constructor
  · intro h
    exact le_antisymm ((x.obj l).le_right j h) ((x.obj l).left_le j h)
  · intro h
    have : j = i := h
    subst j
    exact (x.obj l).left

private theorem path_order {J : Type u} [LinearOrder J] {i j : SimplicialThickening J}
    {n : SimplexCategoryᵒᵖ} (x : (sHom i j).obj n) :
    i ≤ j := SimplicialThickening.Path.le (x.obj 0)

/-- For a map on the Hom spaces of a thickened linear order preserving
identities, only triples of strictly increasing indices need checking. -/
theorem comp_of_strict {J : Type u} [LinearOrder J] (D : SimplicialThickening J → C)
    (m : ∀ i j, sHom i j ⟶ sHom (D i) (D j))
    (mid : ∀ i, eId SSet i ≫ m i i = eId SSet (D i))
    (i j k : SimplicialThickening J) (n : SimplexCategoryᵒᵖ)
    (x : (sHom i j).obj n) (y : (sHom j k).obj n)
    (strictly : i < j → j < k →
      (m i k).app n ((sHomComp i j k).app n (x,y)) =
        (sHomComp _ _ _).app n ((m i j).app n x, (m j k).app n y)) :
    (m i k).app n ((sHomComp i j k).app n (x,y)) =
      (sHomComp _ _ _).app n ((m i j).app n x, (m j k).app n y) := by
  by_cases h : i = j
  · subst j
    rw [loop_eq i n x]
    have hl : (sHomComp i i k).app n ((eId SSet i).app n PUnit.unit, y) = y :=
      congrFun (NatTrans.congr_app (e_id_comp SSet i k) n) y
    have hr : (m i i).app n ((eId SSet i).app n PUnit.unit) =
        (eId SSet (D i)).app n PUnit.unit :=
      congrFun (NatTrans.congr_app (mid i) n) PUnit.unit
    rw [hl, hr]
    exact (congrFun (NatTrans.congr_app (e_id_comp SSet (D i) (D k)) n) _).symm
  by_cases h' : j = k
  · subst k
    rw [loop_eq j n y]
    have hl : (sHomComp i j j).app n (x, (eId SSet j).app n PUnit.unit) = x :=
      congrFun (NatTrans.congr_app (e_comp_id SSet i j) n) x
    have hr : (m j j).app n ((eId SSet j).app n PUnit.unit) =
        (eId SSet (D j)).app n PUnit.unit :=
      congrFun (NatTrans.congr_app (mid j) n) PUnit.unit
    rw [hl, hr]
    exact (congrFun (NatTrans.congr_app (e_comp_id SSet (D i) (D j)) n) _).symm
  exact strictly (lt_of_le_of_ne (path_order x) h) (lt_of_le_of_ne (path_order y) h')

private theorem replace_comp (i j k : T.{u}) (n : SimplexCategoryᵒᵖ)
    (x : (sHom i j).obj n) (y : (sHom j k).obj n)
    (hu : ∀ (m : SimplexCategoryᵒᵖ)
      (v : (sHom (pt 0) (pt 1)).obj m) (w : (sHom (pt 1) (pt 2)).obj m),
      u.app m ((sHomComp _ _ _).app m (v, w)) =
        (a.map (pt 0) (pt 2)).app m ((sHomComp _ _ _).app m (v, w))) :
    (replace a u i k).app n ((sHomComp i j k).app n (x,y)) =
      (sHomComp _ _ _).app n ((replace a u i j).app n x, (replace a u j k).app n y) := by
  apply comp_of_strict a.obj (replace a u) (replace_id a u)
  intro h₁ h₂
  have hs : i = pt 0 ∧ j = pt 1 ∧ k = pt 2 := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain ⟨k⟩ := k
    change i < j at h₁
    change j < k at h₂
    exact ⟨congrArg ULift.up (show i = 0 by omega), congrArg ULift.up (show j = 1 by omega),
      congrArg ULift.up (show k = 2 by omega)⟩
  obtain ⟨rfl, rfl, rfl⟩ := hs
  rw [replace_main, hu, replace_other a u (i := pt 0) (j := pt 1) (by intro; decide),
    replace_other a u (i := pt 1) (j := pt 2) (by intro h; contradiction)]
  exact congrFun (NatTrans.congr_app (a.map_comp (pt 0) (pt 1) (pt 2)) n) (x,y)

end Change

variable {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
  (e : (sHom X Z) _⦋1⦌) (h : (sHom X Z).δ 0 e = homEquiv' _ _ (f ≫ g))

private def across : sHom (pt.{u} 0) (pt 2) ⟶ sHom X Z :=
  interval ≫ SSet.yonedaEquiv.symm e

include h in
private theorem across_comp (n : SimplexCategoryᵒᵖ)
    (x : (sHom (pt.{u} 0) (pt 1)).obj n) (y : (sHom (pt.{u} 1) (pt 2)).obj n) :
    (across e).app n ((sHomComp _ _ _).app n (x,y)) =
      ((triangle f g).map (pt 0) (pt 2)).app n ((sHomComp _ _ _).app n (x,y)) := by
  let θ := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  change (sHom X Z).map (cut ((sHomComp _ _ _).app n (x, y))).op e =
    (eHomEquiv SSet (f ≫ g)).app n PUnit.unit
  rw [cut_comp, op_comp, FunctorToTypes.map_comp_apply]
  change (sHom X Z).map θ ((sHom X Z).δ 0 e) = _
  rw [h]
  exact (congrFun ((eHomEquiv SSet (f ≫ g)).naturality θ) PUnit.unit).symm

/-- The triangle with prescribed short arrows and a specified homotopy
from its long arrow to their composite. -/
def withPath : (SimplicialNerve C) _⦋2⦌ where
  obj := (triangle f g).obj
  map := replace (triangle f g) (across e)
  map_id := replace_id (triangle f g) (across e)
  map_comp i j k := by
    apply NatTrans.ext
    funext n z
    exact replace_comp (triangle f g) (across e) i j k n z.1 z.2 (across_comp f g e h)

theorem withPath_faces (l : X ⟶ Z) (hl : (sHom X Z).δ 1 e = homEquiv' _ _ l) :
    (SimplicialNerve C).δ 2 (withPath f g e h) = edge f ∧
    (SimplicialNerve C).δ 0 (withPath f g e h) = edge g ∧
    (SimplicialNerve C).δ 1 (withPath f g e h) = edge l := by
  have h₁ : short01 (withPath f g e h) = f := by
    apply (homEquiv' X Y).injective
    refine (side (withPath f g e h) 2).trans ?_
    change (replace (triangle f g) (across e) (pt 0) (pt 1)).app (op ⦋0⦌)
      ((nerveEquiv _).symm p01) = _
    rw [replace_other _ _ (by intro; decide)]
    rfl
  have h₂ : short12 (withPath f g e h) = g := by
    apply (homEquiv' Y Z).injective
    refine (side (withPath f g e h) 0).trans ?_
    change (replace (triangle f g) (across e) (pt 1) (pt 2)).app (op ⦋0⦌)
      ((nerveEquiv _).symm p12) = _
    rw [replace_other _ _ (by intro h'; contradiction)]
    rfl
  have h₃ : long02 (withPath f g e h) = l := by
    apply (homEquiv' X Z).injective
    refine (side (withPath f g e h) 1).trans ?_
    change (replace (triangle f g) (across e) (pt 0) (pt 2)).app (op ⦋0⦌)
      ((nerveEquiv _).symm p02) = _
    rw [replace_main]
    change (sHom X Z).map (cut ((nerveEquiv _).symm p02)).op e = _
    rw [cut_long]
    exact hl
  exact ⟨(edge_arrow _).symm.trans (congrArg edge h₁),
    (edge_arrow _).symm.trans (congrArg edge h₂), (edge_arrow _).symm.trans (congrArg edge h₃)⟩

theorem gen_id (X : C) : gen (𝟙 X) = 𝟙 (obj X) := by
  have hi : qedge (𝟙 X) = 𝟙rq (vertex X) := by
    apply SSet.OneTruncation₂.Hom.ext
    let d := (SimplicialNerve C).σ 0 (vertex X)
    have hd : arrow d = 𝟙 X := by
      change (eHomEquiv SSet).symm (eId SSet X) = 𝟙 X
      rw [← eHomEquiv_id, Equiv.symm_apply_apply]
    exact (congrArg edge hd.symm).trans (edge_arrow d)
  unfold gen
  rw [hi]
  exact congrArg (SSet.Truncated.HomotopyCategory.quotientFunctor (trunc C)).map
    (CategoryTheory.Quotient.sound _ (Cat.FreeReflRel.mk (X := vertex X)))

theorem gen_triangle (l : X ⟶ Z) (a : (SimplicialNerve C) _⦋2⦌)
    (ha : (SimplicialNerve C).δ 2 a = edge f ∧ (SimplicialNerve C).δ 0 a = edge g ∧
      (SimplicialNerve C).δ 1 a = edge l) : gen l = gen f ≫ gen g :=
  CategoryTheory.Quotient.sound _ (SSet.Truncated.HoRel₂.mk' (V := trunc C) a
    (qedge f) (qedge g) (qedge l) ha.1.symm ha.2.1.symm ha.2.2.symm)

theorem gen_comp : gen (f ≫ g) = gen f ≫ gen g :=
  gen_triangle f g _ (triangle f g) (triangle_faces f g)

theorem gen_eq (l : X ⟶ Z) (r : X ⟶ Z) (hl : (sHom X Z).δ 1 e = homEquiv' _ _ l)
    (hr : (sHom X Z).δ 0 e = homEquiv' _ _ r) : gen l = gen r := by
  have hh : (sHom X Z).δ 0 e = homEquiv' _ _ (r ≫ 𝟙 Z) := by rw [Category.comp_id, hr]
  rw [gen_triangle r (𝟙 Z) l _ (withPath_faces r (𝟙 Z) e hh l hl), gen_id, Category.comp_id]

private theorem edge_read {x y : Vert C} (a : x ⟶ y) : edge (read a) = a.edge := by
  obtain ⟨b, rfl, rfl⟩ := a
  change edge (𝟙 _ ≫ arrow b ≫ 𝟙 _) = b
  rw [Category.id_comp, Category.comp_id, edge_arrow]

private theorem qedge_surjective {X Y : C} (a : vertex X ⟶ vertex Y) :
    ∃ f : X ⟶ Y, qedge f = a :=
  ⟨read a, SSet.OneTruncation₂.Hom.ext (edge_read a)⟩

private theorem single_edge {x y : Vert C} (p : Quiver.Path x y) :
    ∃ b : x ⟶ y, (quotient C).map b.toPath = (quotient C).map p := by
  induction p with
  | nil =>
    obtain ⟨X, rfl⟩ := (simplicialNerveVertices (C := C)).symm.surjective x
    exact ⟨qedge (𝟙 X), gen_id X⟩
  | @cons y z p q ih =>
    obtain ⟨b, hb⟩ := ih
    change ∃ a, (quotient C).map (Quiver.Hom.toPath a) =
      (quotient C).map (p ≫ q.toPath)
    rw [Functor.map_comp, ← hb]
    clear hb p
    obtain ⟨X, rfl⟩ := (simplicialNerveVertices (C := C)).symm.surjective x
    obtain ⟨Y, rfl⟩ := (simplicialNerveVertices (C := C)).symm.surjective y
    obtain ⟨Z, rfl⟩ := (simplicialNerveVertices (C := C)).symm.surjective z
    obtain ⟨f, rfl⟩ := qedge_surjective b
    obtain ⟨g, rfl⟩ := qedge_surjective q
    exact ⟨qedge (f ≫ g), gen_comp f g⟩

/-- Every path class has a representative consisting of just one arrow. -/
theorem gen_surjective {X Y : C} (a : obj X ⟶ obj Y) : ∃ f : X ⟶ Y, gen f = a := by
  obtain ⟨⟨p⟩⟩ := a
  obtain ⟨b, hb⟩ := single_edge (x := vertex X) (y := vertex Y) p
  obtain ⟨f, rfl⟩ := qedge_surjective b
  exact ⟨f, hb⟩

theorem obj_surjective (x : SSet.hoFunctor.obj (SimplicialNerve C)) : ∃ X : C, obj X = x := by
  obtain ⟨⟨x⟩⟩ := x
  obtain ⟨X, rfl⟩ := (simplicialNerveVertices (C := C)).symm.surjective x
  exact ⟨X, rfl⟩

end GLCFoundations.CoherentNerve

namespace GLCFoundations

open CoherentNerve
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
local notation "KQ" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

/-- The coherent nerve relations on chain maps are exactly chain homotopy. -/
theorem mappingGen_eq_iff {X Y : CochainComplex A ℤ} (f g : X ⟶ Y) :
    letI := mappingSimplicialCategory (A := A) k
    gen f = gen g ↔ Nonempty (Homotopy f g) := by
  letI := mappingSimplicialCategory (A := A) k
  constructor
  · intro w
    have h := congrArg (mappingHo (A := A) k).map w
    rw [mappingHo_gen, mappingHo_gen] at h
    exact ⟨HomotopyCategory.homotopyOfEq f g h⟩
  · intro w
    obtain ⟨e, h₁, h₀⟩ := (homotopy_iff_mappingEdge k f g).mp w
    exact gen_eq e f g h₁ h₀

instance mappingHo_full : (mappingHo (A := A) k).Full where
  map_surjective {x y} f := by
    letI := mappingSimplicialCategory (A := A) k
    obtain ⟨X, rfl⟩ := obj_surjective (C := CochainComplex A ℤ) x
    obtain ⟨Y, rfl⟩ := obj_surjective (C := CochainComplex A ℤ) y
    obtain ⟨g, rfl⟩ := (KQ).map_surjective (X := X) (Y := Y) f
    exact ⟨gen g, mappingHo_gen k g⟩

instance mappingHo_faithful : (mappingHo (A := A) k).Faithful where
  map_injective {x y} f g h := by
    letI := mappingSimplicialCategory (A := A) k
    obtain ⟨X, rfl⟩ := obj_surjective (C := CochainComplex A ℤ) x
    obtain ⟨Y, rfl⟩ := obj_surjective (C := CochainComplex A ℤ) y
    obtain ⟨a, rfl⟩ := gen_surjective (X := X) (Y := Y) f
    obtain ⟨b, rfl⟩ := gen_surjective (X := X) (Y := Y) g
    rw [mappingHo_gen, mappingHo_gen] at h
    exact (mappingGen_eq_iff k a b).mpr ⟨HomotopyCategory.homotopyOfEq a b h⟩

instance mappingHo_essSurj : (mappingHo (A := A) k).EssSurj where
  mem_essImage x := by
    letI := mappingSimplicialCategory (A := A) k
    obtain ⟨X, rfl⟩ := HomotopyCategory.quotient_obj_surjective x
    exact ⟨obj X, ⟨Iso.refl _⟩⟩

instance mappingHo_isEquivalence : (mappingHo (A := A) k).IsEquivalence where

/-- The homotopy category of the coherent nerve of the linear mapping model
is equivalent to the ordinary chain homotopy category. -/
def mappingHoEquivalence : SSet.hoFunctor.obj (mappingNerve (A := A) k) ≌
    HomotopyCategory A (ComplexShape.up ℤ) :=
  (mappingHo k).asEquivalence

end GLCFoundations

namespace GLCFoundations.CoherentNerve

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

private theorem smallFlag {i j : Fin 3} (h : j.val ≤ i.val + 1)
    {n : SimplexCategoryᵒᵖ} (x y : (sHom (pt.{u} i) (pt j)).obj n) : x = y := by
  refine CategoryTheory.Functor.ext (fun l => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  apply SimplicialThickening.hom_ext
  rintro ⟨k⟩
  have step (a b : pt.{u} i ⟶ pt j) (hk : ULift.up k ∈ a.I) : ULift.up k ∈ b.I := by
    have h₁ : i ≤ k := a.left_le _ hk
    have h₂ : k ≤ j := a.le_right _ hk
    rcases show k = i ∨ k = j by omega with rfl | rfl
    · exact b.left
    · exact b.right
  exact ⟨step _ _, step _ _⟩

open scoped Classical

private theorem flag_cut {n : SimplexCategoryᵒᵖ} (z : (sHom (pt.{u} 0) (pt 2)).obj n) :
    (sHom (pt 0) (pt 2)).map (cut z).op (ComposableArrows.mk₁ refinePath) = z := by
  refine CategoryTheory.Functor.ext (fun l => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  change (ComposableArrows.mk₁ refinePath).obj
    (if ULift.up (1 : Fin 3) ∈ (z.obj l).I then 1 else 0) = _
  split
  next h =>
    change (p01 ≫ p12) = z.obj l
    apply SimplicialThickening.hom_ext
    rintro ⟨k⟩
    fin_cases k
    · exact iff_of_true (Or.inl p01.left) (z.obj l).left
    · exact iff_of_true (Or.inl p01.right) h
    · exact iff_of_true (Or.inr p12.right) (z.obj l).right
  next h =>
    change p02 = z.obj l
    apply SimplicialThickening.hom_ext
    rintro ⟨k⟩
    fin_cases k
    · exact iff_of_true p02.left (z.obj l).left
    · refine iff_of_false ?_ h
      rintro ⟨⟨j⟩, _, e⟩
      fin_cases j <;> contradiction
    · exact iff_of_true p02.right (z.obj l).right

variable (t : (SimplicialNerve C) _⦋2⦌)

private theorem recoverLong (n : SimplexCategoryᵒᵖ) (z : (sHom (pt.{u} 0) (pt 2)).obj n) :
    (across (trianglePath t)).app n z = (t.map (pt 0) (pt 2)).app n z := by
  have h := congrFun ((t.map (pt 0) (pt 2)).naturality (cut z).op)
    (ComposableArrows.mk₁ refinePath)
  exact h.symm.trans (congrArg ((t.map (pt 0) (pt 2)).app n) (flag_cut z))

private theorem recoverShort (i : Fin 3) (n : SimplexCategoryᵒᵖ) :
    (eHomEquiv SSet (arrow ((SimplicialNerve C).δ i t))).app n PUnit.unit =
      (t.map _ _).app n ((eHomEquiv SSet (sides i)).app n PUnit.unit) := by
  have h : eHomEquiv SSet (arrow ((SimplicialNerve C).δ i t)) =
      eHomEquiv SSet (sides i) ≫ t.map _ _ := by
    apply (SSet.unitHomEquiv _).injective
    exact side t i
  rw [h]
  rfl

private theorem recoverLoop (i : T.{u}) (n : SimplexCategoryᵒᵖ) (x : (sHom i i).obj n) :
    (eId SSet (t.obj i)).app n PUnit.unit = (t.map i i).app n x := by
  rw [loop_eq i n x]
  exact (congrFun (NatTrans.congr_app (t.map_id i) n) PUnit.unit).symm

/-- The two short arrows and the mapping-space edge recover the entire
coherent triangle, including its action on flags in every dimension. -/
theorem reconstruct :
    withPath (short01 t) (short12 t) (trianglePath t) (trianglePath_tgt t) = t := by
  refine EnrichedFunctor.ext _ ?_ ?_
  · rintro ⟨i⟩
    fin_cases i <;> rfl
  · rintro ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j <;> rw [eqToHom_refl, Category.comp_id] <;>
      apply NatTrans.ext <;> funext n x
    · change (eHomEquiv SSet (𝟙 (t.obj (pt 0)))).app n PUnit.unit = _
      rw [eHomEquiv_id]
      exact recoverLoop t (pt 0) n x
    · exact (recoverShort t 2 n).trans (congrArg ((t.map (pt 0) (pt 1)).app n)
        (smallFlag (i := 0) (j := 1) (by decide) _ _))
    · exact recoverLong t n x
    · exact False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) (path_order (J := ULift.{u} (Fin 3)) x))
    · change (eHomEquiv SSet (𝟙 (t.obj (pt 1)))).app n PUnit.unit = _
      rw [eHomEquiv_id]
      exact recoverLoop t (pt 1) n x
    · exact (recoverShort t 0 n).trans (congrArg ((t.map (pt 1) (pt 2)).app n)
        (smallFlag (i := 1) (j := 2) (by decide) _ _))
    · exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 0) (path_order (J := ULift.{u} (Fin 3)) x))
    · exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) (path_order (J := ULift.{u} (Fin 3)) x))
    · change (eHomEquiv SSet (𝟙 (t.obj (pt 2)))).app n PUnit.unit = _
      rw [eHomEquiv_id]
      exact recoverLoop t (pt 2) n x

end GLCFoundations.CoherentNerve

namespace GLCFoundations.CoherentNerve

/-- The direct path followed by the path through the middle vertex. -/
abbrev intervalFlag : (sHom (pt.{u} 0) (pt 2)) _⦋1⦌ := ComposableArrows.mk₁ refinePath

theorem intervalFlag_mem (k : Fin 3) (l : Fin 2) :
    ULift.up k ∈ (intervalFlag.{u}.obj l).I ↔ k = 0 ∨ k = 2 ∨ k = 1 ∧ l = 1 := by
  fin_cases l
  · change ULift.up k ∈ p02.{u}.I ↔ _
    constructor
    · rintro ⟨⟨j⟩, _, hj⟩
      fin_cases j
      · exact .inl (congrArg ULift.down hj.symm)
      · exact .inr (.inl (congrArg ULift.down hj.symm))
    · rintro (rfl|rfl|⟨_, h⟩)
      · exact p02.left
      · exact p02.right
      · contradiction
  · change ULift.up k ∈ (p01.{u} ≫ p12).I ↔ _
    fin_cases k
    · exact iff_of_true (Or.inl p01.left) (.inl rfl)
    · exact iff_of_true (Or.inl p01.right) (.inr (.inr ⟨rfl,rfl⟩))
    · exact iff_of_true (Or.inr p12.right) (.inr (.inl rfl))

/-- Reading the path of the constructed coherent triangle recovers
the specified edge itself, including its interior. -/
theorem trianglePath_withPath {C : Type v} [Category.{u} C] [SimplicialCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (e : (sHom X Z) _⦋1⦌)
    (h : (sHom X Z).δ 0 e = homEquiv' _ _ (f ≫ g)) :
    trianglePath (withPath f g e h) = e := by
  classical
  have eq : cut intervalFlag.{u} = 𝟙 ⦋1⦌ := by
    ext i : 3
    change (if ULift.up (1 : Fin 3) ∈ (intervalFlag.{u}.obj i).I then (1 : Fin 2) else 0) = i
    rw [intervalFlag_mem]
    fin_cases i <;> simp
  change (replace (triangle f g) (across e) (pt 0) (pt 2)).app (op ⦋1⦌) intervalFlag = _
  rw [replace_main]
  change (sHom X Z).map (cut intervalFlag).op e = e
  rw [eq, op_id, CategoryTheory.Functor.map_id]
  rfl

end GLCFoundations.CoherentNerve
