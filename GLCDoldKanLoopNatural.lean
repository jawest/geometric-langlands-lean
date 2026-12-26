import GLCAmitsurLoopGroup

/-! Naturality of the zero-based fundamental group in the path-groupoid
model. This import chain only uses simplicial modules and Dold–Kan.
In particular it does not import the word complex or derived comparison. -/

open CategoryTheory Simplicial Opposite GLCAmitsurLoop
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCDoldKanLoop
variable {k : Type u} [CommRing k] {X Y : SimplicialObject (ModuleCat.{u} k)}
  (f : X ⟶ Y)

def forgetMap : space X ⟶ space Y := whiskerRight f (forget (ModuleCat k))

def onPaths : SSet.hoFunctor.obj (space X) ⥤ SSet.hoFunctor.obj (space Y) :=
  SSet.hoFunctor.map (forgetMap f)

abbrev graphMap := SSet.oneTruncation₂.map ((SSet.truncation 2).map (forgetMap f))

theorem onPaths_gen {x y : Vert X} (e : x ⟶ y) :
    (onPaths f).map (gen X e) = gen Y ((graphMap f).map e) := by
  rfl

theorem point : (graphMap f).obj (origin X) = origin Y :=
  map_zero (f.app (op ⦋0⦌)).hom

def pointIso : (onPaths f).obj (base X) ≅ base Y :=
  eqToIso (congrArg (paths Y).obj (point f))

def piMap : piOne X →* piOne Y :=
  (Aut.autMulEquivOfIso (pointIso f)).toMonoidHom.comp ((onPaths f).mapAut (base X))

private theorem gen_change {x y : Vert Y} (h : x = y) (a : x ⟶ x) :
    (eqToIso (congrArg (paths Y).obj h)).inv ≫ gen Y a ≫
      (eqToIso (congrArg (paths Y).obj h)).hom = gen Y (Quiver.homOfEq a h h) := by
  subst y
  change 𝟙 _ ≫ gen Y a ≫ 𝟙 _ = gen Y a
  rw [Category.id_comp, Category.comp_id]

theorem piMap_turn (v : basedEdges X) :
    piMap f (turn X v) = turn Y (mapBasedEdge X f v) := by
  apply Aut.ext
  change (pointIso f).inv ≫ (onPaths f).map (gen X (arrow X v)) ≫ (pointIso f).hom =
    gen Y (arrow Y (mapBasedEdge X f v))
  rw [onPaths_gen, pointIso, gen_change]
  apply congrArg (gen Y)
  apply SSet.OneTruncation₂.Hom.ext
  rw [SSet.OneTruncation₂.homOfEq_edge]
  · rfl
  · exact point f

theorem naturality (p : piOne X) :
    (piHomology Y (piMap f p)).toAdd =
      (HomologicalComplex.homologyMap (Abelian.DoldKan.N.map f) 1).hom
        (piHomology X p).toAdd := by
  obtain ⟨v,rfl⟩ := turn_surjective X p
  rw [piMap_turn, piHomology_turn, piHomology_turn, edgeClass_naturality]

end GLCDoldKanLoop
