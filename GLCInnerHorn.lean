import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Inner two-horns of the homotopy coherent nerve

An ordinary diagram gives a coherent simplex by using the same arrow
on every path with given endpoints. In dimension one the relevant
path categories have at most one object, so every edge arises this way.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.CoherentNerve

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

private abbrev Thick (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n+1)))

private abbrev index {n : ℕ} (i : Thick.{u} n) : Fin (n+1) :=
  (show ULift (Fin (n+1)) from i).down

private theorem ordered {n : ℕ} {i j : Thick.{u} n} {t : SimplexCategoryᵒᵖ}
    (z : (sHom i j).obj t) : index i ≤ index j :=
  SimplicialThickening.Path.le (J := ULift.{u} (Fin (n+1))) (i := i) (j := j) (z.obj 0)

private def onPaths {n : ℕ} (D : ComposableArrows C n) (i j : Thick.{u} n) :
    sHom i j ⟶ sHom (D.obj (index i)) (D.obj (index j)) where
  app t z := (eHomEquiv SSet (D.map (homOfLE (ordered z)))).app t PUnit.unit
  naturality s t θ := by
    funext z
    exact congrFun ((eHomEquiv SSet (D.map (homOfLE (ordered z)))).naturality θ) PUnit.unit

/-- An ordinary string of composable arrows as a coherent simplex.
All paths between fixed endpoints receive the same composite. -/
def strict {n : ℕ} (D : ComposableArrows C n) : (SimplicialNerve C) _⦋n⦌ where
  obj i := D.obj (index i)
  map i j := onPaths D i j
  map_id i := by
    apply NatTrans.ext
    funext t z
    change (eHomEquiv SSet (D.map (𝟙 (index i)))).app t PUnit.unit =
      (eId SSet (D.obj (index i))).app t PUnit.unit
    rw [D.map_id, eHomEquiv_id]
  map_comp i j k := by
    apply NatTrans.ext
    funext t z
    let f := homOfLE (ordered z.1)
    let g := homOfLE (ordered z.2)
    change (eHomEquiv SSet (D.map (f ≫ g))).app t PUnit.unit =
      (eComp SSet _ _ _).app t ((eHomEquiv SSet (D.map f)).app t PUnit.unit,
        (eHomEquiv SSet (D.map g)).app t PUnit.unit)
    rw [D.map_comp, eHomEquiv_comp]
    rfl

/-- The strict simplices commute with every face and degeneracy. -/
def comparison (C : Type v) [Category.{u} C] [SimplicialCategory C] :
    nerve C ⟶ SimplicialNerve C where
  app _ D := strict D
  naturality s t θ := by
    funext D
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl, Category.comp_id]
    rfl

variable {X Y Z : C}

/-- The coherent edge associated to an ordinary arrow. -/
def edge (f : X ⟶ Y) : (SimplicialNerve C) _⦋1⦌ := strict (ComposableArrows.mk₁ f)

/-- The triangle with constant homotopy on its long edge. -/
def triangle (f : X ⟶ Y) (g : Y ⟶ Z) : (SimplicialNerve C) _⦋2⦌ :=
  strict (ComposableArrows.mk₂ f g)

theorem triangle_faces (f : X ⟶ Y) (g : Y ⟶ Z) :
    (SimplicialNerve C).δ 2 (triangle f g) = edge f ∧
    (SimplicialNerve C).δ 0 (triangle f g) = edge g ∧
    (SimplicialNerve C).δ 1 (triangle f g) = edge (f ≫ g) := by
  have h (i : Fin 3) : (SimplicialNerve C).δ i (triangle f g) =
      strict ((nerve C).δ i (ComposableArrows.mk₂ f g)) :=
    (congrFun ((comparison C).naturality (SimplexCategory.δ i).op) (ComposableArrows.mk₂ f g)).symm
  rw [h, h, h, nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq, nerve.δ₁_mk₂_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- The two objects of the thickened interval. -/
abbrev edgePoint (i : Fin 2) : SimplicialThickening (ULift.{u} (Fin 2)) := ULift.up i

private theorem path_unique {i j : Thick.{u} 1} (x y : i ⟶ j) : x = y := by
  apply SimplicialThickening.hom_ext
  intro t
  have endpoint (p : i ⟶ j) (h : t ∈ p.I) : t = i ∨ t = j := by
    have h₁ : index i ≤ index t := p.left_le t h
    have h₂ : index t ≤ index j := p.le_right t h
    have h₃ : index t = index i ∨ index t = index j := by omega
    exact h₃.imp (fun h => ULift.ext _ _ h) (fun h => ULift.ext _ _ h)
  constructor
  · intro h
    rcases endpoint x h with rfl | rfl
    · exact y.left
    · exact y.right
  · intro h
    rcases endpoint y h with rfl | rfl
    · exact x.left
    · exact x.right

private theorem hom_unique {i j : Thick.{u} 1} {t : SimplexCategoryᵒᵖ}
    (x y : (sHom i j).obj t) : x = y := by
  refine CategoryTheory.Functor.ext (fun _ => path_unique _ _) ?_
  intro _ _ _
  exact Subsingleton.elim _ _

private def step : edgePoint.{u} 0 ⟶ edgePoint.{u} 1 where
  I := Set.univ
  left_le i _ := show (0 : Fin 2) ≤ (i : ULift (Fin 2)).down from Fin.zero_le _
  le_right i _ := show (i : ULift (Fin 2)).down ≤ (1 : Fin 2) from Fin.le_last _

/-- Read off the ordinary arrow by evaluating on the unique path. -/
def arrow (e : (SimplicialNerve C) _⦋1⦌) : e.obj (edgePoint 0) ⟶ e.obj (edgePoint 1) :=
  (eHomEquiv SSet).symm (eHomEquiv SSet step ≫ e.map (edgePoint 0) (edgePoint 1))

theorem arrow_edge (f : X ⟶ Y) : arrow (edge f) = f :=
  (eHomEquiv SSet).symm_apply_apply f

private theorem map_self (e : (SimplicialNerve C) _⦋1⦌) (i : Thick.{u} 1)
    (t : SimplexCategoryᵒᵖ) (x : (sHom i i).obj t) :
    (eId SSet (e.obj i)).app t PUnit.unit = (e.map i i).app t x := by
  rw [hom_unique x ((eId SSet i).app t PUnit.unit)]
  exact (congrFun (NatTrans.congr_app (e.map_id i) t) PUnit.unit).symm

theorem edge_arrow (e : (SimplicialNerve C) _⦋1⦌) : edge (arrow e) = e := by
  refine EnrichedFunctor.ext _ ?_ ?_
  · rintro ⟨i⟩
    fin_cases i <;> rfl
  · rintro ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j <;> rw [eqToHom_refl, Category.comp_id] <;>
      apply NatTrans.ext <;> funext t x
    · change (eHomEquiv SSet (𝟙 (e.obj (edgePoint 0)))).app t PUnit.unit = _
      rw [eHomEquiv_id]
      exact map_self e (edgePoint 0) t x
    · change (eHomEquiv SSet (arrow e)).app t PUnit.unit = _
      rw [arrow, Equiv.apply_symm_apply]
      exact congrArg ((e.map (edgePoint 0) (edgePoint 1)).app t) (hom_unique _ _)
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (ordered x))
    · change (eHomEquiv SSet (𝟙 (e.obj (edgePoint 1)))).app t PUnit.unit = _
      rw [eHomEquiv_id]
      exact map_self e (edgePoint 1) t x

private theorem edge_transport {Y' : C} (h : Y = Y') (g : Y' ⟶ Z) :
    edge (eqToHom h ≫ g) = edge g := by
  subst Y'
  rw [eqToHom_refl, Category.id_comp]

/-- Paste two edges along their shared endpoint. -/
def join (e d : (SimplicialNerve C) _⦋1⦌)
    (h : e.obj (edgePoint 1) = d.obj (edgePoint 0)) : (SimplicialNerve C) _⦋2⦌ :=
  triangle (arrow e) (eqToHom h ≫ arrow d)

theorem join_faces (e d : (SimplicialNerve C) _⦋1⦌)
    (h : e.obj (edgePoint 1) = d.obj (edgePoint 0)) :
    (SimplicialNerve C).δ 2 (join e d h) = e ∧
    (SimplicialNerve C).δ 0 (join e d h) = d ∧
    (SimplicialNerve C).δ 1 (join e d h) = edge (arrow e ≫ eqToHom h ≫ arrow d) := by
  have H := triangle_faces (arrow e) (eqToHom h ≫ arrow d)
  rw [edge_arrow, edge_transport, edge_arrow] at H
  exact H

theorem join_edges (f : X ⟶ Y) (g : Y ⟶ Z) :
    join (edge f) (edge g) rfl = triangle f g := by
  unfold join
  rw [eqToHom_refl, Category.id_comp, arrow_edge, arrow_edge]

private theorem face_val (j : Fin 3) (hj : j ≠ 1) :
    (SSet.horn.face.{u} 1 j hj).val = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) :=
  SSet.stdSimplex.yonedaEquiv_map (SimplexCategory.δ j)

variable (a : (Λ[2, 1] : SSet) ⟶ SimplicialNerve C)

/-- The first prescribed edge, opposite vertex 2. -/
abbrev firstEdge : (SimplicialNerve C) _⦋1⦌ :=
  a.app _ (SSet.horn.face 1 (2 : Fin 3) (by decide))

/-- The second prescribed edge, opposite vertex 0. -/
abbrev secondEdge : (SimplicialNerve C) _⦋1⦌ :=
  a.app _ (SSet.horn.face 1 (0 : Fin 3) (by decide))

theorem sharedVertex :
    (firstEdge a).obj (edgePoint 1) = (secondEdge a).obj (edgePoint 0) := by
  have h : (Λ[2, 1] : SSet.{max u v}).δ 0 (SSet.horn.face 1 (2 : Fin 3) (by decide)) =
      (Λ[2, 1] : SSet.{max u v}).δ 1 (SSet.horn.face 1 (0 : Fin 3) (by decide)) := by
    apply Subtype.ext
    change (Δ[2] : SSet.{max u v}).δ 0 (SSet.horn.face 1 (2 : Fin 3) (by decide)).val =
      (Δ[2] : SSet.{max u v}).δ 1 (SSet.horn.face 1 (0 : Fin 3) (by decide)).val
    rw [face_val, face_val]
    exact congrArg SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1))
  have e : (SimplicialNerve C).δ 0 (firstEdge a) = (SimplicialNerve C).δ 1 (secondEdge a) :=
    (congrFun (a.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (SSet.horn.face 1 (2 : Fin 3) (by decide))).symm.trans
    ((congrArg (a.app _) h).trans (congrFun (a.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (SSet.horn.face 1 (0 : Fin 3) (by decide))))
  exact congrArg (fun t => t.obj (ULift.up (0 : Fin 1))) e

/-- The inner two-horn filler as a map out of the standard simplex. -/
def fill : Δ[2] ⟶ SimplicialNerve C :=
  SSet.yonedaEquiv.symm (join (firstEdge a) (secondEdge a) (sharedVertex a))

theorem fill_restrict : Λ[2, 1].ι ≫ fill a = a := by
  apply SSet.horn.hom_ext
  intro j hj
  change (fill a).app _ (SSet.horn.face 1 j hj).val = _
  rw [face_val]
  have h := join_faces _ _ (sharedVertex a)
  fin_cases j
  · exact h.2.1
  · exact (hj rfl).elim
  · exact h.1

theorem fill_longEdge : (SimplicialNerve C).δ 1 (SSet.yonedaEquiv (fill a)) =
    edge (arrow (firstEdge a) ≫ eqToHom (sharedVertex a) ≫ arrow (secondEdge a)) := by
  rw [fill, Equiv.apply_symm_apply]
  exact (join_faces _ _ _).2.2

/-- The dimension-two instance of Mathlib's inner horn extension condition. -/
theorem innerTwo {i : Fin 3} (b : (Λ[2, i] : SSet) ⟶ SimplicialNerve C)
    (h₀ : 0 < i) (h₂ : i < Fin.last 2) :
    ∃ t : Δ[2] ⟶ SimplicialNerve C, b = Λ[2, i].ι ≫ t := by
  have hi : i = 1 := by
    have h : i.val < 2 := h₂
    omega
  subst i
  exact ⟨fill b, (fill_restrict b).symm⟩

theorem edge_injective : Function.Injective (edge (X := X) (Y := Y)) := by
  have h {e d : (SimplicialNerve C) _⦋1⦌} (p : e = d) : HEq (arrow e) (arrow d) := by
    cases p
    rfl
  intro f g he
  have H := h he
  rw [arrow_edge, arrow_edge] at H
  exact eq_of_heq H

/-- Restrict the strict triangle to its two short edges. -/
def hornOf (f : X ⟶ Y) (g : Y ⟶ Z) : (Λ[2, 1] : SSet) ⟶ SimplicialNerve C :=
  Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm (triangle f g)

theorem hornOf_edges (f : X ⟶ Y) (g : Y ⟶ Z) :
    firstEdge (hornOf f g) = edge f ∧ secondEdge (hornOf f g) = edge g := by
  constructor
  · change (SSet.yonedaEquiv.symm (triangle f g)).app _
      (SSet.horn.face 1 (2 : Fin 3) (by decide)).val = _
    rw [face_val]
    exact (triangle_faces f g).1
  · change (SSet.yonedaEquiv.symm (triangle f g)).app _
      (SSet.horn.face 1 (0 : Fin 3) (by decide)).val = _
    rw [face_val]
    exact (triangle_faces f g).2.1

theorem fill_hornOf (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.yonedaEquiv (fill (hornOf f g)) = triangle f g := by
  rw [fill, Equiv.apply_symm_apply]
  have aux (e d : (SimplicialNerve C) _⦋1⦌) (he : e = edge f) (hd : d = edge g)
      (h : e.obj (edgePoint 1) = d.obj (edgePoint 0)) : join e d h = triangle f g := by
    subst e d
    exact join_edges f g
  exact aux _ _ (hornOf_edges f g).1 (hornOf_edges f g).2 _

end GLCFoundations.CoherentNerve
