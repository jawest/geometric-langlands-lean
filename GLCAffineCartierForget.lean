import GLCAffineCartierNaturality

/-!
# Lifting matching maps to maps of connections

Only the two affine maps need to be tested. The localization squares force
the overlap components, which are computed by localizing the horizontal maps.
-/

open CategoryTheory Polynomial AlgebraicGeometry
namespace GLCAffineCartier.Descent
open TwoChart Punctured Geometry Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {C D : Chart (diffOpen k p)} {P Q : Connections k p}

def forgetChartMap (f : C ⟶ D) : forgetChart C ⟶ forgetChart D where
  affine := (underlyingFunctor k p).map f.affine
  overlap := (underlyingFunctor k p).map ((upstairs k p).ι.map f.overlap)
  square := by
    apply (downstairs k).ι.map_injective
    exact congrArg (fun a => ((upstairs k p).ι ⋙ underlyingFunctor k p).map a) f.square

def forgetMap (f : P ⟶ Q) : forgetPair P ⟶ forgetPair Q where
  zero := forgetChartMap f.zero
  infinity := forgetChartMap f.infinity
  square := f.square

def forgetPairs (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    Connections k p ⥤ Modules k where
  obj := forgetPair
  map := forgetMap
  map_id _ := matching_ext rfl rfl
  map_comp _ _ := matching_ext rfl rfl

theorem forget_injective : Function.Injective (forgetMap (P := P) (Q := Q)) := by
  intro f g h
  apply matching_ext
  · exact HorizontalHom.ext (congrArg (fun a : forgetPair P ⟶ forgetPair Q =>
      a.zero.affine.hom) h)
  · exact HorizontalHom.ext (congrArg (fun a : forgetPair P ⟶ forgetPair Q =>
      a.infinity.affine.hom) h)

def Intertwines (f : forgetChart C ⟶ forgetChart D) : Prop :=
  Function.Semiconj f.affine.hom C.affine.conn.op D.affine.conn.op

theorem chart_horizontal (f : forgetChart C ⟶ forgetChart D) :
    Horizontal (chartAction C) (chartAction D) (chartArrow f) ↔ Intertwines f :=
  tilde_horizontal_iff C.affine D.affine f.affine.hom

def liftArrow (f : forgetChart C ⟶ forgetChart D) (h : Intertwines f) : C ⟶ D :=
  let g : C.affine ⟶ D.affine := ⟨f.affine.hom, h⟩
  ⟨g, C.frame.hom ≫ (diffOpen k p).map g ≫ D.frame.inv, by simp⟩

theorem liftArrow_forget (f : forgetChart C ⟶ forgetChart D) (h : Intertwines f) :
    forgetChartMap (liftArrow f h) = f := affine_ext rfl

theorem lift_iff (f : forgetPair P ⟶ forgetPair Q) :
    (∃! g : P ⟶ Q, forgetMap g = f) ↔
      Intertwines (C := P.zero) (D := Q.zero) f.zero ∧
      Intertwines (C := P.infinity) (D := Q.infinity) f.infinity := by
  constructor
  · rintro ⟨g, rfl, _⟩
    exact ⟨g.zero.affine.comm, g.infinity.affine.comm⟩
  · rintro ⟨h₀, h₁⟩
    let u := liftArrow (C := P.zero) (D := Q.zero) f.zero h₀
    let v := liftArrow (C := P.infinity) (D := Q.infinity) f.infinity h₁
    have hu : forgetChartMap u = f.zero := liftArrow_forget _ _
    have hv : forgetChartMap v = f.infinity := liftArrow_forget _ _
    let g : P ⟶ Q := {
      zero := u
      infinity := v
      square := by
        intro x
        let T := moduleTransitions k
        change T.sections.map (forgetChartMap v) (T.run (forgetPair P).forward x) =
          T.run (forgetPair Q).forward (T.sections.map (forgetChartMap u) x)
        rw [hu, hv]
        exact f.square x }
    have hg : forgetMap g = f := MatchingMap.ext hu hv
    exact ⟨g, hg, fun l hl => forget_injective (hl.trans hg.symm)⟩

end
end GLCAffineCartier.Descent
