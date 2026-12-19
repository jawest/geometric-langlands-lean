import GLCAffineCechCategory

/-! Ordinary base change for the presented affine Čech equivalence.
The reindexed presentation uses invariant modules. The comparison with
scheme pullback includes the actual transition on the double overlap. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffinePullbackTower
open GLCAffineOverlapScheme GLCAffineCechCategory GLCAffineTildeFunctor

namespace GLCAffineCechBaseChange
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option maxRecDepth 450
set_option quotPrecheck false

section Coherence
variable {X Y Z W : Scheme.{u}}

private theorem mate (f : Y ⟶ X) (g : Z ⟶ Y) {M : X.Modules} {N : Z.Modules}
    (v : (pull (g ≫ f)).obj M ⟶ N) :
    (schemeAdj f).homEquiv M _ ((schemeAdj g).homEquiv _ N
      (((pullCompIso g f).app M).hom ≫ v)) = (schemeAdj (g ≫ f)).homEquiv M N v := by
  have k := pullCompIso_homEquiv g f v
  rw [Adjunction.comp_homEquiv] at k
  exact k.trans (Category.comp_id _)

private theorem mateId (f : Y ⟶ X) (g : Z ⟶ Y) (K : X.Modules) :
    (schemeAdj f).homEquiv K _ ((schemeAdj g).homEquiv _ _
      ((pullCompIso g f).app K).hom) =
      (schemeAdj (g ≫ f)).homEquiv K _ (𝟙 _) := by
  rw [← mate, Category.comp_id]

private theorem three (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z) (M : X.Modules) :
    (pull h).mapIso ((pullCompIso g f).app M) ≪≫ (pullCompIso h (g ≫ f)).app M =
      (pullCompIso h g).app ((pull f).obj M) ≪≫
        (pullCompIso (h ≫ g) f).app M := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  apply ((schemeAdj h).homEquiv _ _).injective
  apply ((schemeAdj g).homEquiv _ _).injective
  apply ((schemeAdj f).homEquiv _ _).injective
  simp only [Functor.comp_obj]
  rw [Adjunction.homEquiv_naturality_left, mate, mate, mateId]
  exact (mateId f (h ≫ g) M).symm

private theorem path {f : Y ⟶ X} {g : Z ⟶ Y} {h : W ⟶ Z}
    {p : Z ⟶ X} {q : W ⟶ Y} {r : W ⟶ X}
    (a : g ≫ f = p) (b : h ≫ g = q) (c : h ≫ p = r) (d : q ≫ f = r) (M : X.Modules) :
    (pull h).mapIso ((pullAlong a).app M) ≪≫ (pullAlong c).app M =
      (pullAlong b).app ((pull f).obj M) ≪≫ (pullAlong d).app M := by
  subst p q r
  have aux {U V T : Scheme.{u}} (l : U ⟶ V) (m : V ⟶ T) :
      pullAlong (show l ≫ m = l ≫ m from rfl) = pullCompIso l m := by
    simp only [pullAlong, eqToIso_refl, Iso.trans_refl]
  simp only [aux]
  exact three f g h M

variable {V U : Scheme.{u}}
    {f : Y ⟶ X} {i : Z ⟶ X} {j : W ⟶ Y} {q : W ⟶ Z}
    {r : U ⟶ V} {l : V ⟶ Y} {s : U ⟶ W} {a : V ⟶ X} {b : U ⟶ Z}

/-- Reassociate actual pullbacks around a commutative square. -/
def turn (e : j ≫ f = q ≫ i) : pull f ⋙ pull j ≅ pull i ⋙ pull q :=
  pullAlong e ≪≫ (pullAlong (show q ≫ i = q ≫ i from rfl)).symm

private theorem turn_app (e : j ≫ f = q ≫ i) (M : X.Modules) :
    (turn e).app M = (pullAlong e).app M ≪≫
      ((pullAlong (show q ≫ i = q ≫ i from rfl)).app M).symm := rfl

private theorem route (e : j ≫ f = q ≫ i) (d : s ≫ j = r ≫ l)
    (ha : l ≫ f = a) (hb : s ≫ q = b) (ht : r ≫ a = b ≫ i) (M : X.Modules) :
    (pull s).mapIso ((turn e).app M) ≪≫ (pullAlong hb).app ((pull i).obj M) ≪≫
      (pullAlong (show b ≫ i = b ≫ i from rfl)).app M =
    (turn d).app ((pull f).obj M) ≪≫ (pull r).mapIso ((pullAlong ha).app M) ≪≫
      (pullAlong ht).app M := by
  have c : s ≫ q ≫ i = b ≫ i := by rw [← Category.assoc, hb]
  have w : (r ≫ l) ≫ f = b ≫ i := by rw [Category.assoc, ha, ht]
  rw [← path (show q ≫ i = q ≫ i from rfl) hb c rfl M,
    path ha (show r ≫ l = r ≫ l from rfl) ht w M]
  simp only [turn_app, Functor.mapIso_trans,
    Functor.mapIso_symm, Iso.trans_assoc, Iso.symm_self_id_assoc]
  exact path e d c w M

private theorem pasting {l' : V ⟶ Y} {s' : U ⟶ W}
    (e : j ≫ f = q ≫ i) (d : s ≫ j = r ≫ l) (d' : s' ≫ j = r ≫ l')
    (ha : l ≫ f = a) (ha' : l' ≫ f = a) (hb : s ≫ q = b) (hb' : s' ≫ q = b)
    (M : X.Modules) :
    (pull s).mapIso ((turn e).app M) ≪≫ (pullAlong hb).app ((pull i).obj M) ≪≫
        ((pullAlong hb').app ((pull i).obj M)).symm =
    (turn d).app ((pull f).obj M) ≪≫
      (pull r).mapIso ((pullAlong ha).app M ≪≫ ((pullAlong ha').app M).symm) ≪≫
        ((turn d').app ((pull f).obj M)).symm ≪≫ (pull s').mapIso ((turn e).app M) := by
  have ht : r ≫ a = b ≫ i := by
    rw [← ha, ← Category.assoc, ← d, Category.assoc, e, ← Category.assoc, hb]
  have h := route e d ha hb ht M
  have h' := route e d' ha' hb' ht M
  rw [Functor.mapIso_trans, Functor.mapIso_symm]
  apply Iso.ext
  have k := congrArg Iso.hom h
  have k' := congrArg Iso.hom h'
  simp only [Iso.trans_hom, Iso.symm_hom] at k k' ⊢
  apply (cancel_mono ((pullAlong hb').app ((pull i).obj M)).hom).mp
  apply (cancel_mono ((pullAlong (show b ≫ i = b ≫ i from rfl)).app M).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, k', k]

end Coherence

private theorem natural {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ≅ G) {U V : C} (a : U ≅ V) :
    F.mapIso a ≪≫ α.app V = α.app U ≪≫ (G).mapIso a :=
  Iso.ext (α.hom.naturality a.hom)

private def along {C D E H : Type*} [Category C] [Category D] [Category E] [Category H]
    (e : C ≌ D) (g : E ≌ H) (f : C ⥤ E) :
    f ⋙ g.functor ≅ e.functor ⋙ e.inverse ⋙ f ⋙ g.functor :=
  NatIso.ofComponents (fun M => (f ⋙ g.functor).mapIso (e.unitIso.app M)) (by
    intro M N h
    exact (Functor.map_comp (f ⋙ g.functor) h (e.unit.app N)).symm.trans
      ((congrArg (f ⋙ g.functor).map (e.unit.naturality h)).trans
        ((f ⋙ g.functor).map_comp _ _)))

private def back {C D E H : Type*} [Category C] [Category D] [Category E] [Category H]
    (e : C ≌ D) (g : E ≌ H) (f : C ⥤ E) :
    e.inverse ⋙ f ≅ (e.inverse ⋙ f ⋙ g.functor) ⋙ g.inverse :=
  NatIso.ofComponents (fun M => g.unitIso.app (f.obj (e.inverse.obj M))) (by
    intro M N h
    exact g.unit.naturality (f.map (e.inverse.map h)))

/-- Compatibility of a forward and inverse square with the two counits. -/
def CounitSquare {C D E H : Type*} [Category C] [Category D] [Category E] [Category H]
    (e : C ≌ D) (g : E ≌ H) (f : C ⥤ E) (r : D ⥤ H)
    (a : f ⋙ g.functor ≅ e.functor ⋙ r) (b : e.inverse ⋙ f ≅ r ⋙ g.inverse) : Prop :=
  ∀ M, g.functor.map (b.hom.app M) ≫ g.counit.app (r.obj M) =
    a.hom.app (e.inverse.obj M) ≫ r.map (e.counit.app M)

private theorem mate_counit {C D E H : Type*} [Category C] [Category D] [Category E] [Category H]
    (e : C ≌ D) (g : E ≌ H) (f : C ⥤ E) (M : D) :
    g.functor.map ((back e g f).hom.app M) ≫ g.counit.app ((e.inverse ⋙ f ⋙ g.functor).obj M) =
      (along e g f).hom.app (e.inverse.obj M) ≫
        (e.inverse ⋙ f ⋙ g.functor).map (e.counit.app M) := by
  refine (g.functor_unit_comp (f.obj (e.inverse.obj M))).trans ?_
  exact ((Functor.map_comp (f ⋙ g.functor) _ _).symm.trans
    ((congrArg (f ⋙ g.functor).map (e.unit_inverse_comp M)).trans
      ((f ⋙ g.functor).map_id _))).symm

variable (A B C D : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra C D] [Algebra A C]
local notation "Sh[" R "]" => inducedFunctor (tildeFunctor R).obj

/-- Scalar extension as a functor on presentations with actual sheaf morphisms. -/
def base : Associated A ⥤ Associated C :=
  forward A C ⋙ (show Descent A C ⥤ Associated C from {
    obj := fun X => X.M
    map := fun f => f.val })

/-- This presentation realizes the actual pullback along Spec C → Spec A. -/
def baseIso : Sh[A] ⋙ pull (cover A C) ≅ base A C ⋙ Sh[C] := comparison A C

variable [Module.FaithfullyFlat A B] [Module.FaithfullyFlat C D]
local notation "E" => GLCAffineCechCategory.equivalence A B
local notation "G" => GLCAffineCechCategory.equivalence C D

/-- Reindex by choosing the presentation extended from the invariant sheaf.
The geometric comparison below specifies the map on the cover and overlap. -/
def reindex : Descent A B ⥤ Descent C D := (E).inverse ⋙ base A C ⋙ (G).functor

def forwardSquare : base A C ⋙ (G).functor ≅ (E).functor ⋙ reindex A B C D :=
  along E G (base A C)

def inverseSquare : (E).inverse ⋙ base A C ≅ reindex A B C D ⋙ (G).inverse :=
  back E G (base A C)

/-- The two natural comparisons are mates for the actual recovery counits. -/
theorem counit_square :
    CounitSquare E G (base A C) (reindex A B C D) (forwardSquare A B C D) (inverseSquare A B C D) :=
  mate_counit E G (base A C)

-- Paste the two endpoint frames around the pullback square.
private theorem cube {V W X Y : Type*} [Category V] [Category W] [Category X] [Category Y]
    (L R : V ⥤ W) (J : V ⥤ X) (K : W ⥤ Y) (P Q : X ⥤ Y)
    (u : J ⋙ P ≅ L ⋙ K) (v : J ⋙ Q ≅ R ⋙ K)
    {M N : V} {M' N' : X} (a : M ≅ N) (b : J.obj M ≅ M') (c : M' ≅ N')
    (g : L.obj M ≅ R.obj M) (t : L.obj N ≅ R.obj N)
    (g' : P.obj M' ≅ Q.obj M') (t' : P.obj N' ≅ Q.obj N')
    (ha : L.mapIso a ≪≫ t = g ≪≫ R.mapIso a)
    (hb : P.mapIso b ≪≫ g' = u.app M ≪≫ K.mapIso g ≪≫ (v.app M).symm ≪≫ Q.mapIso b)
    (hc : P.mapIso c ≪≫ t' = g' ≪≫ Q.mapIso c) :
    P.mapIso (J.mapIso a.symm ≪≫ b ≪≫ c) ≪≫ t' =
      u.app N ≪≫ K.mapIso t ≪≫ (v.app N).symm ≪≫
        Q.mapIso (J.mapIso a.symm ≪≫ b ≪≫ c) := by
  have ua : P.mapIso (J.mapIso a.symm) ≪≫ u.app M =
      u.app N ≪≫ K.mapIso (L.mapIso a.symm) := natural u a.symm
  have va : K.mapIso (R.mapIso a.symm) ≪≫ (v.app M).symm =
      (v.app N).symm ≪≫ Q.mapIso (J.mapIso a.symm) := natural v.symm a.symm
  have h : L.mapIso a.symm ≪≫ g = t ≪≫ R.mapIso a.symm := by
    apply Iso.ext
    rw [Functor.mapIso_symm, Functor.mapIso_symm, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc,
      ← Iso.trans_hom, ha, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have x := congrArg K.mapIso h
  simp only [Functor.mapIso_trans, Iso.trans_assoc] at x ⊢
  rw [hc, ← Iso.trans_assoc _ g', hb, Iso.trans_assoc, ← Iso.trans_assoc _ (u.app M),
    ua, Iso.trans_assoc, Iso.trans_assoc (K.mapIso g), Iso.trans_assoc (v.app M).symm,
    ← Iso.trans_assoc _ (K.mapIso g), x, Iso.trans_assoc,
    ← Iso.trans_assoc _ (v.app M).symm, va, Iso.trans_assoc]

/-- Recovery as a natural isomorphism on the cover. -/
def recovery : (E).inverse ⋙ Sh[A] ⋙ pull (cover A B) ≅ upstairs A B :=
  NatIso.ofComponents (fun X => (comparison A B).app ((E).inverse.obj X) ≪≫
    (upstairs A B).mapIso ((E).counitIso.app X)) (by
    intro X Y f
    have u := (comparison A B).hom.naturality ((E).inverse.map f)
    have v := congrArg (upstairs A B).map ((E).counit_naturality f)
    simp only [Functor.comp_map, Functor.map_comp] at u v
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    erw [← Category.assoc, u, Category.assoc]
    exact congrArg (fun h => (comparison A B).hom.app ((E).inverse.obj X) ≫ h) v)

/-- Two successive pullbacks presented by the new forward functor. -/
def extended : Sh[A] ⋙ pull (cover A C) ⋙ pull (cover C D) ≅
    base A C ⋙ forward C D ⋙ upstairs C D :=
  NatIso.ofComponents (fun M => (pull (cover C D)).mapIso ((baseIso A C).app M) ≪≫
    (comparison C D).app ((base A C).obj M)) (by
    intro M N f
    have u := congrArg (pull (cover C D)).map ((baseIso A C).hom.naturality f)
    have v := (comparison C D).hom.naturality ((base A C).map f)
    simp only [Functor.map_comp, Functor.comp_map] at u v
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    rw [← Category.assoc, u, Category.assoc]
    exact congrArg (fun h => (pull (cover C D)).map ((baseIso A C).hom.app M) ≫ h) v)

local notation "Sp[" R "]" => Spec (CommRingCat.of R)
variable {j : Sp[D] ⟶ Sp[B]} (e : j ≫ cover A B = cover C D ≫ cover A C)

/-- The map on the cover is ordinary scheme pullback, naturally in all
compatible sheaf maps. The square may in particular be cartesian. -/
def onCover : upstairs A B ⋙ pull j ≅ reindex A B C D ⋙ upstairs C D :=
  NatIso.ofComponents (fun X => (pull j).mapIso ((recovery A B).app X).symm ≪≫
    (turn e).app ((Sh[A]).obj ((E).inverse.obj X)) ≪≫
    (extended A C D).app ((E).inverse.obj X)) (by
    intro X Y f
    have u := congrArg (pull j).map ((recovery A B).inv.naturality f)
    have v := (turn e).hom.naturality ((Sh[A]).map ((E).inverse.map f))
    have w := (extended A C D).hom.naturality ((E).inverse.map f)
    simp only [Functor.map_comp, Functor.comp_map] at u v w
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
      Iso.app_hom]
    rw [← Category.assoc, u, Category.assoc, ← Category.assoc _ ((turn e).hom.app _),
      v, Category.assoc, w]
    simp only [Category.assoc]
    rfl)

/-- Pulling the old recovery counit to the new cover and then changing
presentation agrees with going around the square before scalar extension. -/
theorem onCover_recovery (X : Descent A B) :
    (pull j).mapIso ((recovery A B).app X) ≪≫ (onCover A B C D e).app X =
      (turn e).app ((Sh[A]).obj ((E).inverse.obj X)) ≪≫
        (extended A C D).app ((E).inverse.obj X) := by
  unfold onCover
  rw [NatIso.ofComponents.app, Functor.mapIso_symm, Iso.self_symm_id_assoc]

section
omit [Module.FaithfullyFlat A B] [Module.FaithfullyFlat C D]
local notation "Ω[" R "," S "]" => cover R (S ⊗[R] S)

private theorem sndBase : second A B ≫ cover A B = Ω[A,B] :=
  specTower (R := A) (S := B) (T := GLCAffineOverlapModule.RightRing A B)

private theorem fstBase : first A B ≫ cover A B = Ω[A,B] :=
  (GLCAffineOverlapScheme.isPullback A B).w.trans (sndBase A B)

private def canonical (M : (Sp[A]).Modules) :
    (pull (first A B)).obj ((pull (cover A B)).obj M) ≅
      (pull (second A B)).obj ((pull (cover A B)).obj M) :=
  (pullAlong (fstBase A B)).app M ≪≫ ((pullAlong (sndBase A B)).app M).symm

private theorem canonical_natural {M N : (Sp[A]).Modules} (a : M ≅ N) :
    (pull (first A B)).mapIso ((pull (cover A B)).mapIso a) ≪≫ canonical A B N =
      canonical A B M ≪≫ (pull (second A B)).mapIso ((pull (cover A B)).mapIso a) :=
  natural (pullAlong (fstBase A B) ≪≫ (pullAlong (sndBase A B)).symm) a

private theorem forward_t (M : Associated A) :
    (pull (first A B)).mapIso ((comparison A B).app M) ≪≫ ((forward A B).obj M).t =
      canonical A B ((Sh[A]).obj M) ≪≫ (pull (second A B)).mapIso ((comparison A B).app M) :=
  comparison_transition A B M

end

private theorem recovery_t (X : Descent A B) :
    (pull (first A B)).mapIso ((recovery A B).app X) ≪≫ X.t =
      canonical A B ((Sh[A]).obj ((E).inverse.obj X)) ≪≫
        (pull (second A B)).mapIso ((recovery A B).app X) := by
  have u : (pull (first A B)).mapIso ((upstairs A B).mapIso ((E).counitIso.app X)) ≪≫ X.t =
      ((forward A B).obj ((E).inverse.obj X)).t ≪≫
        (pull (second A B)).mapIso ((upstairs A B).mapIso ((E).counitIso.app X)) :=
    Iso.ext ((E).counit.app X).property
  unfold recovery
  rw [NatIso.ofComponents.app, Functor.mapIso_trans, Functor.mapIso_trans,
    Iso.trans_assoc, u, ← Iso.trans_assoc, forward_t, Iso.trans_assoc]

omit [Module.FaithfullyFlat C D] in
private theorem extended_t (M : Associated A) :
    (pull (first C D)).mapIso ((extended A C D).app M) ≪≫
      ((forward C D).obj ((base A C).obj M)).t =
      canonical C D ((pull (cover A C)).obj ((Sh[A]).obj M)) ≪≫
        (pull (second C D)).mapIso ((extended A C D).app M) := by
  unfold extended
  rw [NatIso.ofComponents.app, Functor.mapIso_trans, Functor.mapIso_trans,
    Iso.trans_assoc, forward_t, ← Iso.trans_assoc]
  have u := canonical_natural C D ((baseIso A C).app M)
  simp only [Functor.comp_obj] at u
  rw [u, Iso.trans_assoc]

/-- The induced map of actual double overlaps. Both projections are in the
same order as in the original cocycle. -/
def overlap : Sp[D ⊗[C] D] ⟶ Sp[B ⊗[A] B] :=
  (GLCAffineOverlapScheme.isPullback A B).lift
    (first C D ≫ j) (second C D ≫ j) (by
      have h := (GLCAffineOverlapScheme.isPullback C D).w
      rw [Category.assoc, Category.assoc, e, ← Category.assoc, h, Category.assoc])

omit [Module.FaithfullyFlat A B] [Module.FaithfullyFlat C D] in
theorem left : first C D ≫ j = overlap A B C D e ≫ first A B :=
  ((GLCAffineOverlapScheme.isPullback A B).lift_fst _ _ _).symm

omit [Module.FaithfullyFlat A B] [Module.FaithfullyFlat C D] in
theorem right : second C D ≫ j = overlap A B C D e ≫ second A B :=
  ((GLCAffineOverlapScheme.isPullback A B).lift_snd _ _ _).symm

/-- After the two canonical reassociations the transition on the new
presentation is exactly the pullback of the supplied transition. -/
theorem onOverlap (X : Descent A B) :
    (pull (first C D)).mapIso ((onCover A B C D e).app X) ≪≫
        ((reindex A B C D).obj X).t =
      (turn (left A B C D e)).app (tilde X.M) ≪≫
        (pull (overlap A B C D e)).mapIso X.t ≪≫
        ((turn (right A B C D e)).app (tilde X.M)).symm ≪≫
        (pull (second C D)).mapIso ((onCover A B C D e).app X) :=
  cube (pull (first A B)) (pull (second A B)) (pull j)
    (pull (overlap A B C D e)) (pull (first C D)) (pull (second C D))
    (turn (left A B C D e)) (turn (right A B C D e)) ((recovery A B).app X)
    ((turn e).app ((Sh[A]).obj ((E).inverse.obj X)))
    ((extended A C D).app ((E).inverse.obj X))
    _ X.t _ ((forward C D).obj ((base A C).obj ((E).inverse.obj X))).t
    (recovery_t A B X)
    (pasting e (left A B C D e) (right A B C D e) (fstBase A B) (sndBase A B)
      (fstBase C D) (sndBase C D) ((Sh[A]).obj ((E).inverse.obj X)))
    (extended_t A C D ((E).inverse.obj X))

end
end GLCAffineCechBaseChange
