import GLCJoinedFrame
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace GLCFoundations.Spaces.Resolution
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open EndpointPath (I)
open PathExtension (endpoint)
variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {t r q : SimplexCategoryᵒᵖ}
  {P X Y : SSet.{u}} {i j l : Finset J}

open SpaceBridge (relative simplex)
variable {n : ℕ}

theorem rim (n : ℕ) : Finite (SpaceBridge.Cell (∂Δ[n] : SSet.{u})) := by
  letI (m : Fin n) := rim_finite.{u} m.val n
  let V := Σ m : Fin n, (∂Δ[n] : SSet.{u}).nonDegenerate m.val
  let f (x : SpaceBridge.Cell (∂Δ[n] : SSet.{u})) : V :=
    ⟨⟨x.1,rim_bound x.1 x.2⟩,x.2⟩
  let g (v : V) : SpaceBridge.Cell (∂Δ[n] : SSet.{u}) := ⟨v.1.val,v.2⟩
  exact Finite.of_injective f (Function.LeftInverse.injective (g:=g) (fun _ => rfl))

def Boundary (p : X ⟶ Y) :=
  ∀ n (a : (∂Δ[n] : SSet) ⟶ X) (b : Δ[n] ⟶ Y), a ≫ p = ∂Δ[n].ι ≫ b →
    ∃ g : Δ[n] ⟶ X, ∂Δ[n].ι ≫ g = a ∧ g ≫ p = b

theorem solve {p : X ⟶ Y} (h : Boundary p) (b : P ⟶ Y) : Part.Solves p b := by
  intro u n c
  have old (t : SimplexCategoryᵒᵖ) (z : (∂Δ[n] : SSet).obj t) :
      c.atMap z.val.down ∈ u.dom.obj t := by
    by_contra g
    exact z.property ((c.fresh _).mp g)
  let a : (∂Δ[n] : SSet) ⟶ X := {
    app t z := u.val _ (old t z)
    naturality := by
      intro t r f
      funext z
      exact (u.val_eq _ _ (c.restrict z.val.down f).symm).trans (u.nat f _ _) }
  let w : Δ[n] ⟶ P := SSet.yonedaEquiv.symm c.x
  have sq : a ≫ p = ∂Δ[n].ι ≫ w ≫ b := by
    ext t z : 2
    exact u.lies _ (old t z)
  obtain ⟨g,e,l⟩ := h n a (w ≫ b) sq
  refine ⟨SSet.yonedaEquiv g,?_,?_⟩
  · exact (congrFun (NatTrans.congr_app l _) (ULift.up (𝟙 ⦋n⦌))).trans
      (congrArg (b.app _) (SSet.yonedaEquiv.apply_symm_apply c.x))
  intro t θ v
  let z : (∂Δ[n] : SSet).obj t := ⟨ULift.up θ,fun s => (c.fresh θ).mpr s v⟩
  refine (congrFun (NatTrans.congr_app e t) z).symm.trans ?_
  exact congrFun (NatTrans.congr_app (SSet.yonedaEquiv.symm_apply_apply g).symm t) z.val

theorem fills {p : X ⟶ Y} (h : Boundary p) : Fills p := by
  intro P B a b e
  let z : Part p b := {
    dom := B
    val := fun {t} x hx => a.app t ⟨x,hx⟩
    nat := fun _ x hx => congrFun (a.naturality _) ⟨x,hx⟩
    lies := fun _ hx => congrFun (NatTrans.congr_app e _) ⟨_,hx⟩ }
  obtain ⟨v,l,u⟩ := z.extend (solve h b)
  exact ⟨v,by apply NatTrans.ext;funext t x;exact u t _ x.property,l⟩

theorem fibrant {p : X ⟶ Y} [SSet.KanComplex Y] (h : Fills p) : SSet.KanComplex X := by
  apply kan_of_horns
  intro n k a
  obtain ⟨b,e⟩ := SSet.KanComplex.hornFilling (a ≫ p)
  obtain ⟨g,l,_⟩ := h _ a b e
  exact ⟨g,l⟩

def forget : Kan.{u} ⥤ SSet.{u} where
  obj x := x.val
  map f := f

def send (c : Cocone D) : all D ⟶ c.pt.val where
  app t x := (c.ι.app (tag x).atS).app t (tag x).val
  naturality := by
    intro t r f
    funext x
    let a := tag ((all D).map f x)
    have e := faces x f
    exact (congrFun (NatTrans.congr_app (c.w (homOfLE e.choose)) r) a.val).symm.trans
      ((congrArg ((c.ι.app (tag x).atS).app r) e.choose_spec).trans
        (congrFun ((c.ι.app (tag x).atS).naturality f) (tag x).val))

theorem square (c : Cocone D) (i) :
    drop D i ≫ c.ι.app i = (part D i).ι ≫ send c := by
  ext t x : 2
  exact congrFun (NatTrans.congr_app (c.w (homOfLE (show (tag x.val).atS ≤ i from x.property))) t)
    (tag x.val).val

def push (D : Finset J ⥤ Kan.{u}) (e : i ≤ j) : (part D i : SSet) ⟶ (part D j : SSet) where
  app _ x := ⟨x.val,le_trans (show (tag x.val).atS ≤ i from x.property) e⟩
  naturality _ _ _ := rfl

theorem push_drop (D : Finset J ⥤ Kan.{u}) (e : i ≤ j) :
    push D e ≫ drop D j = drop D i ≫ (D.map (homOfLE e) : (D.obj i).val ⟶ (D.obj j).val) := by
  ext t x : 2
  exact ((tag x.val).twice x.property e).symm

theorem bounded (a : P ⟶ all D) (fin : Finite (SpaceBridge.Cell P)) :
    ∃ i, ∃ g : P ⟶ (part D i : SSet), g ≫ (part D i).ι = a := by
  letI := Fintype.ofFinite (SpaceBridge.Cell P)
  let v (x : SpaceBridge.Cell P) := (tag (a.app _ x.2.val)).atS
  let s := Finset.univ.biUnion v
  have h (t) (x : P.obj t) : a.app t x ∈ (part D s).obj t := by
    obtain ⟨n,f,_,y,rfl⟩ := P.exists_nonDegenerate (n:=t.unop.len) x
    rw [FunctorToTypes.naturality]
    apply (part D s).map
    exact Finset.subset_biUnion_of_mem v (Finset.mem_univ (⟨n,y⟩ : SpaceBridge.Cell P))
  exact ⟨s,{app := fun t x => ⟨_,h t x⟩
            naturality := fun _ _ f => funext fun x => Subtype.ext (congrFun (a.naturality f) x)},rfl⟩

/-- Finite parameter descent first realizes the simplex at a stage
respecting the whole given boundary. The new tags leave that boundary fixed. -/
theorem global_boundary {c : Cocone D} (hc : IsColimit (forget.mapCocone c)) :
    Boundary (send c) := by
  intro n a b h
  obtain ⟨i,g,rfl⟩ := bounded a (rim n)
  obtain ⟨j,f,w,e,l⟩ := relative hc (rim n) (simplex n) ∂Δ[n].ι (g ≫ drop D i) b
    (by rw [assoc];exact (congrArg (g ≫ ·) (square c i)).trans ((assoc _ _ _).symm.trans h))
  have t : (∂Δ[n].ι ≫ w) = g ≫ push D (leOfHom f) ≫ drop D j := by
    rw [e,assoc,push_drop];rfl
  obtain ⟨z,r,v⟩ := local_fills D j ∂Δ[n] (g ≫ push D (leOfHom f)) w
    (by rw [assoc];exact t.symm)
  refine ⟨z ≫ (part D j).ι,by rw [← assoc,r,assoc];rfl,?_⟩
  rw [assoc,← square,← assoc,v]
  exact l


open Cylinder (sides side side_eq Witness)
open FieldStages.Weights.Telescope.Ordinal (proj)

theorem inverse {p : X ⟶ Y} (h : Fills p) :
    ∃ (s : Y ⟶ X) (H : X ⊗ I ⟶ X), s ≫ p = 𝟙 _ ∧
      endpoint _ 0 ≫ H = 𝟙 _ ∧ endpoint _ 1 ≫ H = p ≫ s := by
  have hp (n) := h (P:=Δ[n]) ∂Δ[n]
  obtain ⟨s,e⟩ := Part.section_of_solves (solve (p:=p) hp (𝟙 Y))
  let a : Fin 2 → (X ⟶ X) := Fin.cases (𝟙 _) (fun _ => p ≫ s)
  have q (j) : a j ≫ p = endpoint _ j ≫ proj X ≫ p := by
    fin_cases j
    · rfl
    change (p ≫ s) ≫ p = p
    rw [assoc,e,comp_id]
  let b := proj X ≫ p
  let u : Part p b := {
    dom := sides X
    val := fun z hz => (a (side hz)).app _ z.1
    nat := by
      intro t r φ z hz
      have v : side ((sides X).map φ hz) = side hz :=
        side_eq _ (congrArg (I.map φ) hz.choose_spec)
      rw [v]
      exact congrFun ((a (side hz)).naturality φ) z.1
    lies := by
      intro t z hz
      exact (congrFun (NatTrans.congr_app (q (side hz)) t) z.1).trans
        (congrArg (fun i => b.app t (z.1,i)) hz.choose_spec.symm) }
  obtain ⟨H,_,v⟩ := u.extend (solve hp b)
  have both (j) : endpoint _ j ≫ H = a j := by
    apply NatTrans.ext
    funext t z
    let x : (X ⊗ I : SSet).obj t := (z,SSet.stdSimplex.const 1 j t)
    have hx : x ∈ (sides X).obj t := ⟨j,rfl⟩
    exact (v t x hx).trans (congrArg (fun i => (a i).app t z) (side_eq hx (j := j) rfl))
  exact ⟨s,H,e,both 0,both 1⟩

open SimplicialCategory
theorem marked {U V : Kan.{u}} (p : U ⟶ V) (h : Fills (forget.map p)) :
    Witness nerve (edge p) := by
  obtain ⟨q,H,r,l,w⟩ := inverse h
  let v : V ⟶ U := q
  obtain ⟨x,u,g⟩ := Subsets.hom_edge H (𝟙 U) (p ≫ v) l w
  let G : V.val ⊗ I ⟶ V.val := proj V.val
  obtain ⟨y,s,t⟩ := Subsets.hom_edge G (𝟙 V) (v ≫ p) rfl r.symm
  obtain ⟨b,c,d⟩ := withPath_faces p v x g _ u
  obtain ⟨i,j,m⟩ := withPath_faces v p y t _ s
  refine ⟨_,_,b,j,c.trans i.symm,d.trans ?_,m.trans ?_⟩
  · exact (ConeRotation.identity_edge _).trans (congrArg (nerve.σ 0) (qedge p).src_eq.symm)
  exact (ConeRotation.identity_edge _).trans (congrArg (nerve.σ 0) (qedge p).tgt_eq.symm)

end GLCFoundations.Spaces.Resolution
