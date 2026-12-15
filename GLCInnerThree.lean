import GLCTetrahedron

/-!
# Both inner three-horns in the homotopy coherent nerve

An inner horn prescribes faces 012 and 123 and one more face.
The latter supplies the starting side of one triangle in the square
of paths from 0 to 3. Apply the Kan condition in that mapping space
to fill the square, then use the resulting coherent tetrahedron.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Three
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y Z W : C}

private def start (e : (sHom X Z) _⦋1⦌) :=
  (homEquiv' X Z).symm ((sHom X Z).δ 1 e)

private theorem src (e : (sHom X Z) _⦋1⦌) :
    (sHom X Z).δ 1 e = homEquiv' X Z (start e) :=
  ((homEquiv' X Z).apply_symm_apply _).symm

private theorem ends {f : X ⟶ Y} {g : Z ⟶ W} (h : edge f = edge g) :
    X = Z ∧ Y = W :=
  ⟨congrArg (fun e => e.obj (edgePoint 0)) h, congrArg (fun e => e.obj (edgePoint 1)) h⟩

private theorem present (a : (SimplicialNerve C) _⦋2⦌) :
    ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z) (s : (sHom X Z) _⦋1⦌)
      (hs : (sHom X Z).δ 0 s = homEquiv' _ _ (f ≫ g)), withPath f g s hs = a :=
  ⟨_, _, _, _, _, _, _, reconstruct a⟩

private theorem alongSpine (l r : (SimplicialNerve C) _⦋2⦌)
    (h : (SimplicialNerve C).δ 0 l = (SimplicialNerve C).δ 2 r) :
    ∃ (X Y Z W : C) (f : X ⟶ Y) (g : Y ⟶ Z) (u : Z ⟶ W)
      (s : (sHom X Z) _⦋1⦌) (t : (sHom Y W) _⦋1⦌)
      (hs : (sHom X Z).δ 0 s = homEquiv' _ _ (f ≫ g))
      (ht : (sHom Y W).δ 0 t = homEquiv' _ _ (g ≫ u)),
      withPath f g s hs = l ∧ withPath g u t ht = r := by
  obtain ⟨X,Y,Z,f,g,s,hs,rfl⟩ := present l
  obtain ⟨Y',Z',W,g',u,t,ht,rfl⟩ := present r
  rw [(withPath_faces f g s hs _ (src s)).2.1, (withPath_faces g' u t ht _ (src t)).1] at h
  obtain ⟨rfl, rfl⟩ := ends h
  obtain rfl := edge_injective h
  exact ⟨X,Y,Z,W,f,g,u,s,t,hs,ht,rfl,rfl⟩

private theorem prescribed (a : (SimplicialNerve C) _⦋2⦌)
    (f : X ⟶ Y) (g : Y ⟶ Z) (h₁ : (SimplicialNerve C).δ 2 a = edge f)
    (h₂ : (SimplicialNerve C).δ 0 a = edge g) :
    ∃ (s : (sHom X Z) _⦋1⦌) (hs : (sHom X Z).δ 0 s = homEquiv' _ _ (f ≫ g)),
      withPath f g s hs = a := by
  obtain ⟨A,B,D,x,y,s,hs,rfl⟩ := present a
  rw [(withPath_faces x y s hs _ (src s)).1] at h₁
  rw [(withPath_faces x y s hs _ (src s)).2.1] at h₂
  obtain ⟨rfl, rfl⟩ := ends h₁
  obtain rfl := (ends h₂).2
  obtain rfl := edge_injective h₁
  obtain rfl := edge_injective h₂
  exact ⟨s, hs, rfl⟩

variable (kan : ∀ X Y : C, SSet.KanComplex (sHom X Y))
include kan

/-- A compatible triple of faces with 023 omitted. -/
theorem missingOne (l r m : (SimplicialNerve C) _⦋2⦌)
    (lr : (SimplicialNerve C).δ 0 l = (SimplicialNerve C).δ 2 r)
    (ml : (SimplicialNerve C).δ 2 m = (SimplicialNerve C).δ 2 l)
    (mr : (SimplicialNerve C).δ 0 m = (SimplicialNerve C).δ 1 r) :
    ∃ a : (SimplicialNerve C) _⦋3⦌, (SimplicialNerve C).δ 3 a = l ∧
      (SimplicialNerve C).δ 0 a = r ∧ (SimplicialNerve C).δ 2 a = m := by
  obtain ⟨X,Y,Z,W,f,g,h,s,t,hs,ht,rfl,rfl⟩ := alongSpine l r lr
  rw [(withPath_faces f g s hs _ (src s)).1] at ml
  rw [(withPath_faces g h t ht _ (src t)).2.2] at mr
  obtain ⟨e,he,rfl⟩ := prescribed m f (start t) ml mr
  haveI := kan X W
  have hc : (sHom X W).δ 0 (post h s) = (sHom X W).δ 0 (pre f t) := by
    rw [post_end h s _ _ hs, pre_end f t _ _ ht, Category.assoc]
  obtain ⟨a,b,hx,ha,hb,hd⟩ := KanSquare.fill e (pre f t) (post h s)
    ((pre_end f t _ _ (src t)).trans he.symm) hc
  let d : Diagram f g h s t := ⟨hs,ht,a,b,ha,hb,hd⟩
  exact ⟨d.tetrahedron, d.face3, d.face0, d.face2 _ (src t) e he hx⟩

/-- A compatible triple of faces with 013 omitted. -/
theorem missingTwo (l r m : (SimplicialNerve C) _⦋2⦌)
    (lr : (SimplicialNerve C).δ 0 l = (SimplicialNerve C).δ 2 r)
    (ml : (SimplicialNerve C).δ 2 m = (SimplicialNerve C).δ 1 l)
    (mr : (SimplicialNerve C).δ 0 m = (SimplicialNerve C).δ 0 r) :
    ∃ a : (SimplicialNerve C) _⦋3⦌, (SimplicialNerve C).δ 3 a = l ∧
      (SimplicialNerve C).δ 0 a = r ∧ (SimplicialNerve C).δ 1 a = m := by
  obtain ⟨X,Y,Z,W,f,g,h,s,t,hs,ht,rfl,rfl⟩ := alongSpine l r lr
  rw [(withPath_faces f g s hs _ (src s)).2.2] at ml
  rw [(withPath_faces g h t ht _ (src t)).2.1] at mr
  obtain ⟨e,he,rfl⟩ := prescribed m (start s) h ml mr
  haveI := kan X W
  have hc : (sHom X W).δ 0 (pre f t) = (sHom X W).δ 0 (post h s) := by
    rw [post_end h s _ _ hs, pre_end f t _ _ ht, Category.assoc]
  obtain ⟨b,a,hx,hb,ha,hd⟩ := KanSquare.fill e (post h s) (pre f t)
    ((post_end h s _ _ (src s)).trans he.symm) hc
  let d : Diagram f g h s t := ⟨hs,ht,a,b,ha,hb,hd.symm⟩
  exact ⟨d.tetrahedron, d.face3, d.face0, d.face1 _ (src s) e he hx⟩

omit kan in
private theorem compatible {i : Fin 4} (a : (Λ[3, i] : SSet) ⟶ SimplicialNerve C)
    {j k : Fin 4} {hj : j ≠ i} {hk : k ≠ i} {r s : Fin 3}
    (h : SimplexCategory.δ r ≫ SimplexCategory.δ j =
         SimplexCategory.δ s ≫ SimplexCategory.δ k) :
    (SimplicialNerve C).δ r (a.app _ (SSet.horn.face i j hj)) =
      (SimplicialNerve C).δ s (a.app _ (SSet.horn.face i k hk)) := by
  have he : (Λ[3, i] : SSet.{max u v}).δ r (SSet.horn.face i j hj) =
      (Λ[3, i] : SSet.{max u v}).δ s (SSet.horn.face i k hk) := by
    apply Subtype.ext
    exact congrArg SSet.stdSimplex.objEquiv.symm h
  exact (congrFun (a.naturality (SimplexCategory.δ r).op) (SSet.horn.face i j hj)).symm.trans
    ((congrArg (a.app _) he).trans
      (congrFun (a.naturality (SimplexCategory.δ s).op) (SSet.horn.face i k hk)))

/-- All prescribed faces of an inner three-horn extend simultaneously. -/
theorem fillFaces {i : Fin 4} (a : (Λ[3, i] : SSet) ⟶ SimplicialNerve C)
    (hi : 0 < i) (hi' : i < 3) :
    ∃ y : (SimplicialNerve C) _⦋3⦌, ∀ j : Fin 4, ∀ hj : j ≠ i,
      (SimplicialNerve C).δ j y = a.app _ (SSet.horn.face i j hj) := by
  rcases show i = 1 ∨ i = 2 by omega with rfl|rfl
  · obtain ⟨y, h₃, h₀, h₂⟩ := missingOne kan
      (a.app _ (SSet.horn.face 1 (3 : Fin 4) (by decide)))
      (a.app _ (SSet.horn.face 1 (0 : Fin 4) (by decide)))
      (a.app _ (SSet.horn.face 1 (2 : Fin 4) (by decide)))
      (compatible a (by ext l : 3; fin_cases l <;> rfl))
      (compatible a (by ext l : 3; fin_cases l <;> rfl))
      (compatible a (by ext l : 3; fin_cases l <;> rfl))
    refine ⟨y, fun j hj => ?_⟩
    fin_cases j
    · exact h₀
    · exact (hj rfl).elim
    · exact h₂
    · exact h₃
  · obtain ⟨y, h₃, h₀, h₁⟩ := missingTwo kan
      (a.app _ (SSet.horn.face 2 (3 : Fin 4) (by decide)))
      (a.app _ (SSet.horn.face 2 (0 : Fin 4) (by decide)))
      (a.app _ (SSet.horn.face 2 (1 : Fin 4) (by decide)))
      (compatible a (by ext l : 3; fin_cases l <;> rfl))
      (compatible a (by ext l : 3; fin_cases l <;> rfl))
      (compatible a (by ext l : 3; fin_cases l <;> rfl))
    refine ⟨y, fun j hj => ?_⟩
    fin_cases j
    · exact h₀
    · exact h₁
    · exact (hj rfl).elim
    · exact h₃

/-- Both inner three-horns in the homotopy coherent nerve of a locally
Kan simplicial category admit fillers. -/
theorem innerThree {i : Fin 4} (a : (Λ[3, i] : SSet) ⟶ SimplicialNerve C)
    (hi : 0 < i) (hi' : i < 3) :
    ∃ b : Δ[3] ⟶ SimplicialNerve C, a = Λ[3, i].ι ≫ b := by
  obtain ⟨y, hy⟩ := fillFaces kan a hi hi'
  refine ⟨SSet.yonedaEquiv.symm y, ?_⟩
  apply SSet.horn.hom_ext
  intro j hj
  change _ = (SSet.yonedaEquiv.symm y).app _ (SSet.horn.face i j hj).val
  have hv : (SSet.horn.face.{max u v} i j hj).val =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) :=
    SSet.stdSimplex.yonedaEquiv_map (SimplexCategory.δ j)
  rw [hv]
  exact (hy j hj).symm

end GLCFoundations.CoherentNerve.Three

namespace GLCFoundations
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]

/-- The dimension-three inner horn condition for the linear mapping model. -/
theorem mappingNerve_innerThree {i : Fin 4} (a : (Λ[3, i] : SSet) ⟶ mappingNerve (A := A) k)
    (hi : 0 < i) (hi' : i < 3) :
    ∃ b : Δ[3] ⟶ mappingNerve (A := A) k, a = Λ[3, i].ι ≫ b := by
  letI := mappingSimplicialCategory (A := A) k
  exact CoherentNerve.Three.innerThree (C := CochainComplex A ℤ)
    (mappingSimplicialCategory_kan k) a hi hi'

end GLCFoundations
