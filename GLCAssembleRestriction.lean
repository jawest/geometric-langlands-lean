import GLCAssembleInitial

/-! # Restriction along any monomorphism of indexing simplicial sets -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open Lifting (Horn Kept)
variable {K L : SSet.{u}} {d : K ⟶ S} {i : Fin (n+2)}
namespace Target
variable (w : Horn (under d) i) (y : S _⦋n+1⦌)

theorem relative (f : L ⟶ K) [Mono f]
    (a : L ⟶ (choices w y : SSet)) (e : a ≫ forget w y = f)
    [SSet.Quasicategory S] (hi : i < Fin.last (n+1))
    (h : (w.map (target d)).Matches y) :
    ∃ c : K ⟶ (choices w y : SSet), c ≫ forget w y = 𝟙 K ∧ f ≫ c = a := by
  let A := Subpresheaf.range f
  have inj (t) := (mono_iff_injective (f.app t)).mp ((NatTrans.mono_iff_mono_app f).mp
    (inferInstance : Mono f) t)
  let g (t) (z : A.obj t) : L.obj t := z.property.choose
  have ge (t) (z : A.obj t) : f.app t (g t z) = z.val := z.property.choose_spec
  let v : Part (forget w y) (𝟙 K) := {
    dom := A
    val := fun {t} z hz => a.app t (g t ⟨z,hz⟩)
    nat := by
      intro r t φ z hz
      rw [← FunctorToTypes.naturality]
      apply congrArg
      apply inj
      rw [ge,FunctorToTypes.naturality,ge]
    lies := fun _ hz => (congrFun (NatTrans.congr_app e _) _).trans (ge _ ⟨_,hz⟩) }
  obtain ⟨c,t,k⟩ := v.extend (solves w y hi h)
  refine ⟨c,t,?_⟩
  apply NatTrans.ext
  funext s z
  let x : A.obj s := ⟨_,z,rfl⟩
  exact (k s x.val x.property).trans (congrArg (a.app s) (inj s (ge s x)))

end Target

theorem restrict_lifts [SSet.Quasicategory S] (f : L ⟶ K) [Mono f] {e : L ⟶ S}
    (q : f ≫ d = e) : BeforeLast (restrict f q) := by
  subst e
  intro n i hi w z h
  let y := z.tip
  have t : (w.map (target d)).Matches y := fun j => congrArg ConeData.tip (h j)
  let a := Target.ofCone w y f z rfl h
  obtain ⟨c,u,r⟩ := Target.relative w y f a rfl hi t
  let b := Target.ofChoice w y c (𝟙 _) u
  refine ⟨⟨y,b.cells,b.base.trans (Category.id_comp _),b.tail⟩,?_,?_⟩
  · intro j
    have g := Target.choose_face w y c (𝟙 _) u t j
    apply ConeData.ext
    · exact t j
    exact (congrArg ConeData.cells g).trans (Category.id_comp _)
  apply ConeData.ext
  · rfl
  change f ≫ c ≫ Target.select w y = z.cells
  rw [← Category.assoc,r]
  rfl

end GLCFoundations.CoherentNerve.Cocones.Assembly
