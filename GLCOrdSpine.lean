import GLCOrdLift

/-! The union of a chain of closed partial lifts is again closed.
Maximality therefore extends a lift over the entire countable ordinal. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Ordinal
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open SimplicialModule.Boundary
variable {n m l : ℕ} {s t : SimplexCategoryᵒᵖ} {S K E : SSet.{u}}
variable {D : naturals.{u}.Subcomplex} {p : E ⟶ K} {b : naturals ⟶ K}

theorem upper (c : Set (Part p b)) (hc : ∀ v ∈ c, Closed v.dom)
    (ht : IsChain (· ≤ ·) c) : ∃ v : Part p b, Closed v.dom ∧ ∀ z ∈ c, z ≤ v := by
  obtain ⟨v,hv⟩ := Part.upper c ht
  let A : naturals.Subcomplex := {
    obj t x := ∃ w ∈ c, x ∈ w.dom.obj t
    map φ _ h := by obtain ⟨w,hw,h⟩ := h; exact ⟨w,hw,w.dom.map φ h⟩ }
  have i : A ≤ v.dom := fun t _ h => (hv _ h.choose_spec.1).choose t h.choose_spec.2
  refine ⟨⟨A,fun {t} x h => v.val x (i t h),fun _ _ _ => v.nat _ _ _,fun _ _ => v.lies _ _⟩,?_,?_⟩
  · intro s t x h y hy
    obtain ⟨w,hw,e⟩ := h
    exact ⟨w,hw,hc w hw e hy⟩
  intro w hw
  exact ⟨fun _ _ h => ⟨w,hw,h⟩,(hv w hw).choose_spec⟩

/-- Extension relative to the entire countable spine. Each strict
increase of the domain in the maximality argument uses one inner horn. -/
theorem extend (hp : Inner p) (f : spine ⟶ E) (h : f ≫ p = inclusion ≫ b) :
    ∃ g : naturals ⟶ E, inclusion ≫ g = f ∧ g ≫ p = b := by
  let A := Subpresheaf.range inclusion.{u}
  have inj (t) := (mono_iff_injective (inclusion.{u}.app t)).mp
    ((NatTrans.mono_iff_mono_app _).mp (inferInstance : Mono inclusion.{u}) t)
  let r (t) (x : A.obj t) : spine.obj t := x.property.choose
  have er (t) (x : A.obj t) : inclusion.app t (r t x) = x.val := x.property.choose_spec
  let u : Part p b := {
    dom := A
    val := fun {t} z hz => f.app t (r t ⟨z,hz⟩)
    nat := by
      intro t s φ z hz
      rw [← FunctorToTypes.naturality]
      apply congrArg
      apply inj
      rw [er,FunctorToTypes.naturality,er]
    lies := fun _ hz => (congrFun (NatTrans.congr_app h _) _).trans
      (congrArg (b.app _) (er _ ⟨_,hz⟩)) }
  obtain ⟨v,le,mx⟩ := zorn_le_nonempty₀ {z : Part p b | Closed z.dom}
    (fun c hc ht _ _ => upper c (fun _ h => hc h) ht) u spine_closed
  have full : ∀ t x, x ∈ v.dom.obj t := by
    by_contra! e
    obtain ⟨g⟩ := firstGap (D := v.dom) le.choose e
    obtain ⟨n,y,i,inc,supp,pivot,pos,last⟩ := exists_sorted _ g.wide
    let a : Attachment v.dom n := ⟨g,y,i,inc,supp,pivot,pos,last⟩
    obtain ⟨w,cl,vw,hw⟩ := Attachment.add v a mx.1 hp
    exact g.out ((mx.2 cl vw).choose _ hw)
  refine ⟨{app := fun t x => v.val x (full t x)
           naturality := fun _ _ φ => funext (fun x => v.nat φ x _)},?_,?_⟩
  · apply NatTrans.ext
    funext t z
    let x : A.obj t := ⟨_,z,rfl⟩
    exact (le.choose_spec t _ x.property).trans (congrArg (f.app t) (inj t (er t x)))
  apply NatTrans.ext
  funext t z
  exact v.lies _ _

theorem spine_lifting (hp : Inner p) : HasLiftingProperty inclusion p := by
  constructor
  intro f g sq
  obtain ⟨l,u,v⟩ := extend hp f sq.w
  exact ⟨⟨l,u,v⟩⟩

end GLCFoundations.FieldStages.Weights.Telescope.Ordinal
