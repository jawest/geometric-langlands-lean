import GLCStraightEnds
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Straight
open CoherentNerve.Span (clock)
open EndpointPath (I run transpose run_pre run_transpose run_eval run_injective)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}
variable {Z : ℕ → SSet.{u}} {r : ∀ i, Z (i+1) ⟶ Z i}
variable {D E : ℕ ⥤ SSet.{u}} {c : Cocone D}

def exchange (X Y Z : SSet.{u}) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Z) ⊗ Y where
  app _ x := ((x.1.1,x.2),x.1.2)
  naturality _ _ _ := rfl

theorem extend_paths [SSet.KanComplex Y] (k : Fin (n+2))
    (a : (Λ[n+1,k] : SSet) ⊗ I ⟶ Y) (b : Fin 2 → (Δ[n+1] ⟶ Y))
    (h : ∀ i, endpoint _ i ≫ a = Λ[n+1,k].ι ≫ b i) :
    ∃ w : Δ[n+1] ⊗ I ⟶ Y, Λ[n+1,k].ι ▷ I ≫ w = a ∧ ∀ i, endpoint _ i ≫ w = b i := by
  let U : SSet.{u} := 𝟙_ SSet
  let v : (U ⊗ I) ⊗ (Λ[n+1,k] : SSet) ⟶ Y := {
    app t x := a.app t (x.2,x.1.2)
    naturality _ _ φ := funext fun x => congrFun (a.naturality φ) (x.2,x.1.2) }
  let d : (Rim U : SSet) ⊗ Δ[n+1] ⟶ Y := {
    app t x := (b (Cylinder.side x.1.property)).app t x.2
    naturality := by
      intro t s φ
      funext x
      have e : Cylinder.side ((Rim U).map φ x.1.property) = Cylinder.side x.1.property :=
        Cylinder.side_eq _ (congrArg (I.map φ) x.1.property.choose_spec)
      change (b (Cylinder.side ((Rim U).map φ x.1.property))).app s _ = _
      rw [e]
      exact congrFun ((b _).naturality φ) x.2 }
  obtain ⟨g,hg,eg⟩ := product_lift (Rim U).ι k v d (by
    apply NatTrans.ext
    funext t x
    exact (congrArg (fun j => a.app t (x.2,j)) x.1.property.choose_spec).trans
      (congrFun (NatTrans.congr_app (h _) t) x.2))
  let w : Δ[n+1] ⊗ I ⟶ Y := {
    app t x := g.app t ((PUnit.unit,x.2),x.1)
    naturality _ _ φ := funext fun x => congrFun (g.naturality φ) ((PUnit.unit,x.2),x.1) }
  refine ⟨w,NatTrans.ext (funext fun t => funext fun x =>
    congrFun (NatTrans.congr_app hg t) ((PUnit.unit,x.2),x.1)),fun i => ?_⟩
  apply NatTrans.ext
  funext t x
  let z := (side U i).app t PUnit.unit
  exact (congrFun (NatTrans.congr_app eg t) (z,x)).trans
    (congrArg (fun j => (b j).app t x) (Cylinder.side_eq z.property (j := i) rfl))

theorem space_kan (r : ∀ i, Z (i+1) ⟶ Z i) (hk : ∀ i, SSet.KanComplex (Z i)) :
    SSet.KanComplex (space r) := by
  apply kan_of_horns
  intro n k a
  have l (i) : ∃ b, leg a i = Λ[n+1,k].ι ≫ b := by
    letI := hk i
    exact SSet.KanComplex.hornFilling _
  choose b hb using l
  have w (i) : ∃ p : Δ[n+1] ⊗ I ⟶ Z i, Λ[n+1,k].ι ▷ I ≫ p = watch a i ∧
      endpoint _ 0 ≫ p = b i ∧ endpoint _ 1 ≫ p = b (i+1) ≫ r i := by
    letI := hk i
    obtain ⟨p,hp,e⟩ := extend_paths k (watch a i) (Fin.cases (b i) (fun _ => b (i+1) ≫ r i))
      (by
        intro j
        fin_cases j
        · exact hb i
        exact (seam a i).trans (congrArg (fun z => z ≫ r i) (hb (i+1))))
    exact ⟨p,hp,e 0,e 1⟩
  choose p hp h0 h1 using w
  have e (i) : endpoint _ 1 ≫ p i = (endpoint _ 0 ≫ p (i+1)) ≫ r i := by rw [h1,h0]
  refine ⟨pack r p e,family_ext fun i => ?_⟩
  rw [watch_pre,watch_pack,hp]

theorem families_kan (D : ℕ ⥤ SSet.{u}) (Y : SSet.{u}) [SSet.KanComplex Y] :
    SSet.KanComplex (families D Y) :=
  space_kan (Z := fun i => maps (D.obj i) Y) (tower D Y) (fun _ => internal_kan _ _)

end GLCFoundations.Spaces.Straight
