import GLCThickSquare

/-!
# A coherent tetrahedron from two triangles in the long Hom

The square is divided into the paths that add vertex 1 first and
the paths that add vertex 2 first. Its two final sides are the
whiskered homotopies of faces 123 and 012 respectively.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
open scoped Classical
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Three

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y Z W : C}

structure Diagram (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (s : (sHom X Z) _⦋1⦌) (t : (sHom Y W) _⦋1⦌) where
  hs : (sHom X Z).δ 0 s = homEquiv' _ _ (f ≫ g)
  ht : (sHom Y W).δ 0 t = homEquiv' _ _ (g ≫ h)
  a : (sHom X W) _⦋2⦌
  b : (sHom X W) _⦋2⦌
  ha : (sHom X W).δ 0 a = pre f t
  hb : (sHom X W).δ 0 b = post h s
  hd : (sHom X W).δ 1 a = (sHom X W).δ 1 b

namespace Diagram
variable {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
  {s : (sHom X Z) _⦋1⦌} {t : (sHom Y W) _⦋1⦌} (d : Diagram f g h s t)

private abbrev base (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :=
  strict (ComposableArrows.mk₃ f g h)

private def maps (i j : T.{u}) : sHom i j ⟶ sHom ((base f g h).obj i) ((base f g h).obj j) :=
  if he : i = p 0 ∧ j = p 2 then by
    obtain ⟨rfl, rfl⟩ := he
    exact along 1 s
  else if he : i = p 1 ∧ j = p 3 then by
    obtain ⟨rfl, rfl⟩ := he
    exact along 2 t
  else if he : i = p 0 ∧ j = p 3 then by
    obtain ⟨rfl, rfl⟩ := he
    exact square d.a d.b d.hd
  else (base f g h).map i j

private theorem maps_id (i : T.{u}) :
    eId SSet i ≫ d.maps i i = eId SSet ((base f g h).obj i) := by
  have hi : d.maps i i = (base f g h).map i i := by
    obtain ⟨i⟩ := i
    fin_cases i <;> rfl
  rw [hi, (base f g h).map_id]

private theorem viaOne (n : SimplexCategoryᵒᵖ)
    (x : (sHom (p.{u} 0) (p 1)).obj n) (y : (sHom (p 1) (p 3)).obj n) :
    (d.maps (p 0) (p 3)).app n ((sHomComp _ _ _).app n (x,y)) =
      (sHomComp X Y W).app n ((d.maps (p 0) (p 1)).app n x, (d.maps (p 1) (p 3)).app n y) := by
  change KanSquare.run d.a d.b (bit 1 ((sHomComp _ _ _).app n (x,y)))
    (bit 2 ((sHomComp _ _ _).app n (x,y))) = _
  rw [bit_cut, bit_after (by decide : (1 : Fin 4) < 2), KanSquare.run_one_left, d.ha]
  exact pre_map f t (bit 2 y)

private theorem viaTwo (n : SimplexCategoryᵒᵖ)
    (x : (sHom (p.{u} 0) (p 2)).obj n) (y : (sHom (p 2) (p 3)).obj n) :
    (d.maps (p 0) (p 3)).app n ((sHomComp _ _ _).app n (x,y)) =
      (sHomComp X Z W).app n ((d.maps (p 0) (p 2)).app n x, (d.maps (p 2) (p 3)).app n y) := by
  change KanSquare.run d.a d.b (bit 1 ((sHomComp _ _ _).app n (x,y)))
    (bit 2 ((sHomComp _ _ _).app n (x,y))) = _
  rw [bit_cut, bit_before (by decide : (1 : Fin 4) < 2), KanSquare.run_one_right _ _ d.hd, d.hb]
  exact post_map h s (bit 1 x)

private theorem triples (i j k : T.{u}) (h₁ : i < j) (h₂ : j < k) :
    (i = p 0 ∧ j = p 1 ∧ k = p 2) ∨ (i = p 0 ∧ j = p 1 ∧ k = p 3) ∨
    (i = p 0 ∧ j = p 2 ∧ k = p 3) ∨ (i = p 1 ∧ j = p 2 ∧ k = p 3) := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  obtain ⟨k⟩ := k
  change i < j at h₁
  change j < k at h₂
  have aux (l r : Fin 4) : (ULift.up l : T.{u}) = p r ↔ l = r :=
    ⟨congrArg ULift.down, congrArg ULift.up⟩
  simp only [aux]
  omega

/-- A simplex of the actual homotopy coherent nerve. -/
def tetrahedron : (SimplicialNerve C) _⦋3⦌ where
  obj := (base f g h).obj
  map := d.maps
  map_id := d.maps_id
  map_comp i j k := by
    apply NatTrans.ext
    funext n z
    refine comp_of_strict _ d.maps d.maps_id i j k n z.1 z.2 ?_
    intro h₁ h₂
    rcases triples i j k h₁ h₂ with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact along_comp f g s (k := 1) z.1 z.2 d.hs
    · exact d.viaOne n z.1 z.2
    · exact d.viaTwo n z.1 z.2
    · exact along_comp g h t (k := 2) z.1 z.2 d.ht

private theorem path_congr {a a' : X ⟶ Y} {b b' : Y ⟶ Z}
    {e e' : (sHom X Z) _⦋1⦌}
    {he : (sHom X Z).δ 0 e = homEquiv' _ _ (a ≫ b)}
    {he' : (sHom X Z).δ 0 e' = homEquiv' _ _ (a' ≫ b')}
    (ha : a = a') (hb : b = b') (hu : e = e') :
    withPath a b e he = withPath a' b' e' he' := by
  subst a' b' e'
  rfl

abbrev face (i : Fin 4) := (SimplicialNerve C).δ i d.tetrahedron

theorem face3 : d.face 3 = withPath f g s d.hs := by
  refine (reconstruct _).symm.trans (path_congr ?_ ?_ ?_)
  · exact (eHomEquiv SSet).symm_apply_apply f
  · exact (eHomEquiv SSet).symm_apply_apply g
  · change (sHom X Z).map (bit 1 (flag 3)).op s = s
    have hb : bit 1 (flag.{u} 3) = 𝟙 ⦋1⦌ := bit_flag 3
    rw [hb, op_id, FunctorToTypes.map_id_apply]

theorem face0 : d.face 0 = withPath g h t d.ht := by
  refine (reconstruct _).symm.trans (path_congr ?_ ?_ ?_)
  · exact (eHomEquiv SSet).symm_apply_apply g
  · exact (eHomEquiv SSet).symm_apply_apply h
  · change (sHom Y W).map (bit 2 (flag 0)).op t = t
    have hb : bit 2 (flag.{u} 0) = 𝟙 ⦋1⦌ := bit_flag 0
    rw [hb, op_id, FunctorToTypes.map_id_apply]

theorem face2 (l : Y ⟶ W) (hl : (sHom Y W).δ 1 t = homEquiv' _ _ l)
    (e : (sHom X W) _⦋1⦌) (he : (sHom X W).δ 0 e = homEquiv' _ _ (f ≫ l))
    (ha : (sHom X W).δ 2 d.a = e) : d.face 2 = withPath f l e he := by
  refine (reconstruct _).symm.trans (path_congr ?_ ?_ ?_)
  · exact (eHomEquiv SSet).symm_apply_apply f
  · apply edge_injective
    refine (edge_arrow _).trans ?_
    have hh : (SimplicialNerve C).δ 0 (d.face 2) = (SimplicialNerve C).δ 1 (d.face 0) :=
      (SimplicialNerve C).δ_comp_δ_apply (i := 0) (j := 1) (by decide) d.tetrahedron
    rw [hh, d.face0]
    exact (withPath_faces g h t d.ht l hl).2.2
  · change KanSquare.run d.a d.b (bit 1 (flag 2)) (bit 2 (flag 2)) = _
    have hb : bit 1 (flag.{u} 2) = 𝟙 ⦋1⦌ := bit_flag 2
    rw [hb, bit_missing, KanSquare.run_start_left, ha]

theorem face1 (l : X ⟶ Z) (hl : (sHom X Z).δ 1 s = homEquiv' _ _ l)
    (e : (sHom X W) _⦋1⦌) (he : (sHom X W).δ 0 e = homEquiv' _ _ (l ≫ h))
    (hb : (sHom X W).δ 2 d.b = e) : d.face 1 = withPath l h e he := by
  refine (reconstruct _).symm.trans (path_congr ?_ ?_ ?_)
  · apply edge_injective
    refine (edge_arrow _).trans ?_
    have hh : (SimplicialNerve C).δ 2 (d.face 1) = (SimplicialNerve C).δ 1 (d.face 3) :=
      ((SimplicialNerve C).δ_comp_δ_apply (i := 1) (j := 2) (by decide) d.tetrahedron).symm
    rw [hh, d.face3]
    exact (withPath_faces f g s d.hs l hl).2.2
  · exact (eHomEquiv SSet).symm_apply_apply h
  · change KanSquare.run d.a d.b (bit 1 (flag 1)) (bit 2 (flag 1)) = _
    have hy : bit 2 (flag.{u} 1) = 𝟙 ⦋1⦌ := bit_flag 1
    rw [hy, bit_missing, KanSquare.run_start_right _ _ d.hd, hb]

end Diagram
end GLCFoundations.CoherentNerve.Three
