import GLCCospanEndpoint

/-! # Reconstruct both cospan simplices from the endpoint path and an extra path -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule PathExtension EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : F ⟶ G)
  {n m : ℕ} {i j : V.{u} n}

open ConeTrack (Extra noExtra)

section
variable (x : Family (endpointFiber k T f) n) (q : Extra k G T n)

abbrev branch (i : V.{u} n) := x.maps i ≫ pullback.fst (underlyingMap (push k T f))
  (EndpointPath.last (mappingModule k T G))

abbrev movie (i : V.{u} n) := run ((x.maps i ≫ pullback.snd (underlyingMap (push k T f))
  (EndpointPath.last (mappingModule k T G))) ≫ incl (mappingModule k T G))

theorem movie_start : endpoint _ 0 ≫ movie k T f x i = zeroOn _ _ := by
  rw [movie, run_eval, Category.assoc, EndpointPath.first]
  rfl

theorem movie_end : endpoint _ 1 ≫ movie k T f x i =
    branch k T f x i ≫ underlyingMap (push k T f) := by
  rw [movie,run_eval,Category.assoc,branch,Category.assoc (x.maps i) (pullback.fst _ _),pullback.condition]
  rfl

theorem movie_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (y : V.{u} m) :
    movie k T f (Family.reindex θ x) y = (induced θ ▷ I) ≫ movie k T f x (act θ y) := by
  simp only [movie,Family.reindex,Category.assoc]
  rw [run_pre]

private theorem movie_compat (i j : V.{u} n) (t : SimplexCategoryᵒᵖ)
    (p : (paths (old i) (old j)).obj t) (a : (leg j).obj t) (b : I.{u}.obj t) :
    (movie k T f x i).app t (Right.join p a,b) = (movie k T f x j).app t (a,b) := by
  let π : paths (old i) (old j) ⊗ leg j ⟶ leg j := {
    app _ z := z.2
    naturality _ _ _ := rfl }
  let c := sHomComp (pt (old i)) (pt (old j)) (pt (endPt n))
  have h : c ≫ x.maps i = π ≫ x.maps j := by
    apply NatTrans.ext
    funext s z
    exact x.prepend i j s z.1 z.2
  have e : (c ▷ I) ≫ movie k T f x i = (π ▷ I) ≫ movie k T f x j := by
    simp only [movie,← run_pre,← Category.assoc,h]
  exact congrFun (NatTrans.congr_app e t) ((p,a),b)

def combine (i : V.{u} n) : leg i ⊗ I ⟶ underlying (mappingModule k T G) where
  app t z := (show (mappingModule k T G).obj t from (movie k T f x i).app t z) +
    (show (mappingModule k T G).obj t from (q.val i).app t z)
  naturality r s θ := by
    funext z
    refine Eq.trans ?_ (map_add ((mappingModule k T G).map θ).hom _ _).symm
    exact congrArg₂ (fun x y : (mappingModule k T G).obj s => x+y)
      (congrFun ((movie k T f x i).naturality θ) z) (congrFun ((q.val i).naturality θ) z)

def firstRecipe : letI := mappingSimplicialCategory (A := A) k
                  Recipe f.op (op T) n := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨⟨branch k T f x,?_⟩,combine k T f x q,?_,?_⟩
  · intro i j t p a
    exact congrArg (pullback.fst (underlyingMap (push k T f))
      (EndpointPath.last (mappingModule k T G)) |>.app t) (x.prepend i j t p a)
  · intro i j t p a b
    exact congrArg₂ (fun x y : (mappingModule k T G).obj t => x+y)
      (movie_compat k T f x i j t p a b) (q.compat i j t p a b)
  intro i t a
  have h := movie_end k T f x (i := i)
  rw [← postcomposition] at h
  have e := congrFun (NatTrans.congr_app h t) a
  have d := congrFun (NatTrans.congr_app (q.finish i) t) a
  exact (congrArg₂ (fun x y : (mappingModule k T G).obj t => x+y) e d).trans (add_zero _)

def otherRecipe (Z : CochainComplex A ℤ) :
    letI := mappingSimplicialCategory (A := A) k
    Recipe (0 : Z ⟶ G).op (op T) n := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨⟨fun _ => zeroOn _ _,fun _ _ _ _ _ => rfl⟩,q.val,q.compat,?_⟩
  intro i t a
  exact (congrFun (NatTrans.congr_app (q.finish i) t) a).trans
    (zero_comp_apply (G := G) (Z := Z) k T t 0).symm

def realizePair (Z : CochainComplex A ℤ) : (dualFiber k T f Z) _⦋n⦌ := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨(firstRecipe k T f x q).build,(otherRecipe k T q Z).build,seam_eq ?_⟩
  intro i t a
  rw [Recipe.track_build, Recipe.track_build]
  exact (congrArg (fun y : (mappingModule k T G).obj t => y +
    (show (mappingModule k T G).obj t from (q.val i).app t (a,clock t 0)))
      (congrFun (NatTrans.congr_app (movie_start k T f x (i := i)) t) a)).trans (zero_add _)

theorem realize_arm :
    letI := mappingSimplicialCategory (A := A) k
    arm (realizePair k T f x q Z).left i = branch k T f x i :=
  letI := mappingSimplicialCategory (A := A) k
  Recipe.arm_build (firstRecipe k T f x q) i

theorem realize_zero :
    letI := mappingSimplicialCategory (A := A) k
    arm (realizePair k T f x q Z).right i = zeroOn (mappingModule k T Z) _ :=
  letI := mappingSimplicialCategory (A := A) k
  Recipe.arm_build (otherRecipe k T q Z) i

theorem realize_left :
    letI := mappingSimplicialCategory (A := A) k
    track (realizePair k T f x q Z).left i = combine k T f x q i :=
  letI := mappingSimplicialCategory (A := A) k
  Recipe.track_build (firstRecipe k T f x q) i

theorem realize_right :
    letI := mappingSimplicialCategory (A := A) k
    track (realizePair k T f x q Z).right i = q.val i :=
  letI := mappingSimplicialCategory (A := A) k
  Recipe.track_build (otherRecipe k T q Z) i

theorem realize_pull (Z : CochainComplex A ℤ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (r : Extra k G T m)
    (e : ∀ y : V.{u} m, r.val y = (induced θ ▷ I) ≫ q.val (act θ y)) :
    (dualFiber k T f Z).map θ.op (realizePair k T f x q Z) =
      realizePair k T f (Family.reindex θ x) r Z := by
  letI := mappingSimplicialCategory (A := A) k
  change Pair.pull (turn θ) _ = _
  apply Pair.ext
  · apply side_ext
    · intro y
      dsimp only [Pair.pull]
      rw [arm_pull, realize_arm, realize_arm]
      rfl
    intro y
    dsimp only [Pair.pull]
    rw [track_pull,realize_left,realize_left]
    apply NatTrans.ext
    funext t a
    simp only [NatTrans.comp_app,types_comp_apply,combine,movie_pull,e]
    rfl
  apply side_ext
  · intro y
    dsimp only [Pair.pull]
    rw [arm_pull,realize_zero,realize_zero]
    rfl
  intro y
  dsimp only [Pair.pull]
  rw [track_pull,realize_right,realize_right,e]

theorem endpoint_realize (Z : CochainComplex A ℤ) :
    endpointFamily k T f (realizePair k T f x q Z) = x := by
  letI := mappingSimplicialCategory (A := A) k
  apply Family.ext
  funext i
  rw [← Category.id_comp ((endpointFamily k T f _).maps i)]
  apply toEndpoint_eq
  · rw [Category.id_comp,realize_arm]
  rw [difference,realize_left,realize_right]
  apply NatTrans.ext
  funext t a
  exact add_sub_cancel_right (show (mappingModule k T G).obj t from (movie k T f x i).app t a)
    (show (mappingModule k T G).obj t from (q.val i).app t a)

end

def sectionFlags (Z : CochainComplex A ℤ) : rightFiber k T f ⟶ dualFiber k T f Z where
  app s x := realizePair (n := s.unop.len) k T f x.down (noExtra k G T _) Z
  naturality r s θ := by
    funext x
    exact (realize_pull (n := r.unop.len) k T f x.down (noExtra k G T _) Z
      (arr θ.unop) (noExtra k G T _) (fun _ => rfl)).symm

theorem section_comparison (Z : CochainComplex A ℤ) :
    sectionFlags k T f Z ≫ compareFlags k T f Z = 𝟙 _ := by
  apply NatTrans.ext
  funext s x
  apply ULift.ext
  exact endpoint_realize (n := s.unop.len) k T f x.down (noExtra k G T _) Z

end GLCFoundations.FiberCone.Cospan
