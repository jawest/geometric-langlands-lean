import GLCCappedRestriction
open CategoryTheory Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones Assembly
open PathExtension EndpointPath
variable {K L S : SSet.{u+1}} [SSet.Quasicategory S]

/-- Two maps into the indexing shape, homotopic over the diagram, give
an actual comparison edge over the identity between the induced cocones. -/
theorem compare {d : K ⟶ S} (H : K ⊗ I ⟶ K) (p : K ⟶ K)
    (h : H ≫ d = hold K ≫ d) (a : endpoint K 0 ≫ H = p)
    (b : endpoint K 1 ≫ H = 𝟙 K) (e : p ≫ d = d) (x : ConeData d 0) :
    ∃ z : ConeData d 1, (under d).δ 1 z = x ∧
      (under d).δ 0 z = (restrict p e).app _ x ∧ z.tip = S.σ 0 x.tip := by
  let m := hold K ≫ d
  let r (i : Fin 2) := restrict (d := m) (endpoint K i) (e := d) rfl
  let y : ConeData m 0 := (restrict (hold K) rfl).app _ x
  let w : ConeData m 0 := (restrict H h).app _ x
  have eq : (r 1).app _ w = x := by
    refine ConeData.ext rfl ?_
    change endpoint K 1 ≫ H ≫ x.cells = x.cells
    rw [← Category.assoc,b,Category.id_comp]
  have emp : (r 0).app _ w = (restrict p e).app _ x := by
    refine ConeData.ext rfl ?_
    change endpoint K 0 ≫ H ≫ x.cells = p ≫ x.cells
    rw [← Category.assoc,a]
  have c : Covers (r 1) := FiniteSubcomplex.Envelope.covers (endClosure K) rfl
  obtain ⟨z,l,t,f⟩ := covers_edge c y w ((under d).σ 0 x)
    (Fixed.reflexive _ _ _) ((Fixed.reflexive _ _ _).trans eq.symm)
  exact ⟨(r 0).app _ z,
    (congrFun ((r 0).naturality (SimplexCategory.δ 1).op) z).symm.trans
      (congrArg ((r 0).app _) l),
    (congrFun ((r 0).naturality (SimplexCategory.δ 0).op) z).symm.trans
      ((congrArg ((r 0).app _) t).trans emp),congrArg ConeData.tip f⟩

omit [SSet.Quasicategory S] in
theorem identity (x : S _⦋0⦌) : Cylinder.Witness S (S.σ 0 x) := by
  let z := S.σ 0 (S.σ 0 x)
  exact ⟨z,z,Fixed.flat S x 2,Fixed.flat S x 0,(Fixed.flat S x 0).trans (Fixed.flat S x 2).symm,
    (Fixed.flat S x 1).trans (congrArg (S.σ 0) (Fixed.reflexive _ _ 1).symm),
    (Fixed.flat S x 1).trans (congrArg (S.σ 0) (Fixed.reflexive _ _ 0).symm)⟩

/-- Restrict any initial cocone to the section. The indexing deformation
need not fix the section throughout, only its projection. -/
theorem descend (r : K ⟶ L) (s : L ⟶ K) (back : s ≫ r = 𝟙 _)
    (H : K ⊗ I ⟶ K) (h : H ≫ r = hold K ≫ r)
    (a : endpoint K 0 ≫ H = r ≫ s) (b : endpoint K 1 ≫ H = 𝟙 K)
    {d : L ⟶ S} {x : ConeData (r ≫ d) 0} (hx : IsColimitVertex (r ≫ d) x) :
    IsColimitVertex d ((restrict s (show s ≫ r ≫ d = d by
      rw [← Category.assoc,back,Category.id_comp])).app _ x) := by
  let i := restrict (d := d) r rfl
  let j := restrict (d := r ≫ d) s (e := d) (by rw [← Category.assoc,back,Category.id_comp])
  have e : i ≫ j = 𝟙 _ := by
    apply NatTrans.ext
    funext t y
    refine ConeData.ext rfl ?_
    change s ≫ r ≫ y.cells = y.cells
    rw [← Category.assoc,back,Category.id_comp]
  letI := under_quasi d
  apply reflect i j e
  obtain ⟨z,l,t,v⟩ := compare H (r ≫ s)
    (by rw [← Category.assoc,h,Category.assoc]) a b
    (by rw [Category.assoc,← Category.assoc s,back,Category.id_comp]) x
  have u := Cylinder.push_initial (target (r ≫ d)) (target_lifts _) z
    (show Cylinder.Witness S z.tip by rw [v];exact identity _) (by rw [l]; exact hx)
  rw [t] at u
  exact u

end GLCFoundations.FilteredField.Capped
