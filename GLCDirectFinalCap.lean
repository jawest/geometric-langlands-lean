import GLCDirectFinalChain
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.DirectFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open EndpointPath (I hold)
open PathExtension (endpoint)
open FiniteSubcomplex.Envelope
open FilteredField
variable {K S T E : SSet.{u+1}} {A : T.Subcomplex} {B U V W : K.Subcomplex}
  {p : E ⟶ K} {t s : SimplexCategoryᵒᵖ}

theorem Rim.congr (w : Rim p B U A) {x z : K.obj t} {h : x ∈ U.obj t} {k : z ∈ U.obj t}
    {y : T.obj t} {a : x ∈ B.obj t ∨ y ∈ A.obj t} {c : z ∈ B.obj t ∨ y ∈ A.obj t}
    (e : x = z) : w.val x h y a = w.val z k y c := by subst z;rfl

theorem contracted (H : (U : SSet) ⊗ I ⟶ (U : SSet))
    (first : ∀ t x, (H.app t (x,clock t 0)).val ∈ B.obj t)
    (last : ∀ t x, H.app t (x,clock t 1) = x)
    (stay : ∀ t x i, x.val ∈ B.obj t → (H.app t (x,i)).val ∈ B.obj t) : Good B U := by
  intro E p hp T A w
  let M := (U : SSet) ⊗ T
  let D : M.Subcomplex := {
    obj t z := z.1.val ∈ B.obj t ∨ z.2 ∈ A.obj t
    map φ _ h := h.imp (fun i => B.map φ i) (fun i => A.map φ i) }
  let b : M ⊗ I ⟶ K := {
    app t z := (H.app t (z.1.1,z.2)).val
    naturality _ _ φ := funext fun z => congrArg Subtype.val
      (congrFun (H.naturality φ) (z.1.1,z.2)) }
  let f : M ⟶ E := {
    app t z := w.val _ (H.app t (z.1,clock t 0)).property z.2 (.inl (first _ _))
    naturality := by
      intro t s φ
      funext z
      refine Eq.trans ?_ (w.nat φ _ (H.app t (z.1,clock t 0)).property z.2 (.inl (first _ _)))
      have e := congrFun (H.naturality φ) (z.1,clock t 0)
      exact w.congr (congrArg Subtype.val e) }
  let G : (D : SSet) ⊗ I ⟶ E := {
    app t z := w.val _ (H.app t (z.1.val.1,z.2)).property z.1.val.2
      (z.1.property.imp_left (stay _ _ _))
    naturality := by
      intro t s φ
      funext z
      refine Eq.trans ?_ (w.nat φ _ (H.app t (z.1.val.1,z.2)).property z.1.val.2
        (z.1.property.imp_left (stay _ _ _)))
      exact w.congr (congrArg Subtype.val (congrFun (H.naturality φ) (z.1.val.1,z.2))) }
  obtain ⟨L,m,_,n⟩ := Cylinder.lift hp D b f G
    (fun t z => w.lies _ (H.app t (z.1,clock t 0)).property z.2 (.inl (first _ _)))
    (fun t z i => w.lies _ (H.app t (z.val.1,i)).property z.val.2 (z.property.imp_left (stay _ _ _)))
    (fun _ _ => rfl)
  let Z := endpoint M 1 ≫ L
  refine ⟨⟨le_rfl,fun {t} x h y => Z.app t (⟨x,h⟩,y),?_,?_,?_⟩⟩
  · intro t s φ x h y
    exact congrFun (Z.naturality φ) (⟨x,h⟩,y)
  · intro t x h y
    exact (congrFun (NatTrans.congr_app m t) ((⟨x,h⟩,y),clock t 1)).trans
      (congrArg Subtype.val (last _ _))
  intro t x h y i
  refine (n t ⟨(⟨x,h⟩,y),i⟩ (clock t 1)).trans ?_
  exact w.congr (congrArg Subtype.val (last t ⟨x,h⟩))

end GLCFoundations.DirectFinal
