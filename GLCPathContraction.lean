import GLCPathExtension

/-!
# A based simplicial contraction of the path object

The cylinder uses the cartesian product in simplicial sets. Reconstruct
a simplicial map from degreewise data agreeing with the identity at
time zero and with zero at time one and along the basepoint.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.PathExtension
open ConnectiveFiber SimplicialModule
variable {k : Type u} [Field k] (B : CochainComplex (ModuleCat.{u} k) ℤ)

def endpoint (S : SSet.{u}) (i : Fin 2) : S ⟶ S ⊗ Δ[1] where
  app j x := (x, SSet.stdSimplex.const 1 i j)
  naturality _ _ _ := rfl

def zeroOn (X : SimplicialObject (ModuleCat.{u} k)) (S : SSet.{u}) : S ⟶ underlying X where
  app j _ := (0 : X.obj j)
  naturality i j a := by funext x; exact (map_zero (X.map a).hom).symm

def zeroLine (X : SimplicialObject (ModuleCat.{u} k)) : Δ[1] ⟶ underlying X ⊗ Δ[1] where
  app j t := ((0 : X.obj j), t)
  naturality i j a := by funext x; exact Prod.ext (map_zero (X.map a).hom).symm rfl

private def startValue (n : ℕ) (z : (space B ⊗ Δ[1] : SSet.{u}) _⦋n⦌) : (paths B) _⦋n⦌ :=
  if z.2.down.toOrderHom 0 = 0 then z.1 else 0

def contraction : space B ⊗ Δ[1] ⟶ space B :=
  realize B (S := space B ⊗ Δ[1]) (startValue B)

theorem contraction_start : endpoint (space B) 0 ≫ contraction B = 𝟙 (space B) := by
  apply realize_restrict
  intro n x
  rfl

theorem contraction_end : endpoint (space B) 1 ≫ contraction B = zeroOn (paths B) (space B) := by
  apply realize_restrict
  intro n x
  rfl

theorem contraction_based : zeroLine (paths B) ≫ contraction B = zeroOn (paths B) Δ[1] := by
  apply realize_restrict
  intro n x
  unfold startValue
  split <;> rfl

theorem contraction_start_apply (j : SimplexCategoryᵒᵖ) (x : (paths B).obj j) :
    (contraction B).app j (x, SSet.stdSimplex.const 1 0 j) = x :=
  congrFun (NatTrans.congr_app (contraction_start B) j) x

theorem contraction_end_apply (j : SimplexCategoryᵒᵖ) (x : (paths B).obj j) :
    (contraction B).app j (x, SSet.stdSimplex.const 1 1 j) = (0 : (paths B).obj j) :=
  congrFun (NatTrans.congr_app (contraction_end B) j) x

theorem contraction_zero_apply (j : SimplexCategoryᵒᵖ) (t : Δ[1].obj j) :
    (contraction B).app j ((0 : (paths B).obj j), t) = (0 : (paths B).obj j) :=
  congrFun (NatTrans.congr_app (contraction_based B) j) t

/-- The contraction traces an actual edge from each vertex to zero. -/
def track (x : (paths B) _⦋0⦌) : (paths B) _⦋1⦌ :=
  (contraction B).app (op ⦋1⦌) (((paths B).σ 0).hom x, SSet.stdSimplex.edge 1 0 1 (by decide))

theorem track_faces (x : (paths B) _⦋0⦌) :
    ((paths B).δ 1).hom (track B x) = x ∧ ((paths B).δ 0).hom (track B x) = 0 := by
  let t : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)
  have h (i : Fin 2) : ((paths B).δ i).hom (track B x) =
      (contraction B).app (op ⦋0⦌)
        (((paths B).δ i).hom (((paths B).σ 0).hom x), Δ[1].δ i t) :=
    (congrFun ((contraction B).naturality (SimplexCategory.δ i).op)
      (((paths B).σ 0).hom x, t)).symm
  have h₁ : Δ[1].δ 1 t = SSet.stdSimplex.const 1 0 _ :=
    SSet.stdSimplex.obj₀Equiv.injective rfl
  have h₀ : Δ[1].δ 0 t = SSet.stdSimplex.const 1 1 _ :=
    SSet.stdSimplex.obj₀Equiv.injective rfl
  constructor
  · rw [h, h₁, contraction_start_apply]
    exact congrArg (fun f => ModuleCat.Hom.hom f x) ((paths B).δ_comp_σ_succ (i := (0 : Fin 1)))
  · rw [h, h₀, contraction_end_apply]

/-- The vertical edge has no normalized degree-two path coordinate. -/
theorem track_slot (x : (paths B) _⦋0⦌) :
    (slot B 1).hom (track B x) = 0 := by
  let t : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.edge 1 0 1 (by decide)
  refine realize_slot_zero B (startValue B) (((paths B).σ 0).hom x, t) ?_
  have e : ((paths B).δ 1).hom (((paths B).σ 0).hom x) = x :=
    congrArg (fun f => ModuleCat.Hom.hom f x) ((paths B).δ_comp_σ_succ (i := (0 : Fin 1)))
  change ((paths B).σ 0).hom x =
    ((paths B).σ 0).hom (((paths B).δ 1).hom (((paths B).σ 0).hom x))
  rw [e]

section Through
variable {X Y : SimplicialObject (ModuleCat.{u} k)} (a : X ⟶ paths B) (p : paths B ⟶ Y)

/-- Based simplicial nullhomotopy for a composite through the path object. -/
def through : underlying X ⊗ Δ[1] ⟶ underlying Y :=
  (underlyingMap a ▷ (Δ[1] : SSet.{u})) ≫ contraction B ≫ underlyingMap p

theorem through_start : endpoint (underlying X) 0 ≫ through B a p =
    underlyingMap a ≫ underlyingMap p := by
  apply NatTrans.ext
  funext j x
  exact congrArg (p.app j).hom (contraction_start_apply B j ((a.app j).hom x))

theorem through_end : endpoint (underlying X) 1 ≫ through B a p = zeroOn Y (underlying X) := by
  apply NatTrans.ext
  funext j x
  exact (congrArg (p.app j).hom (contraction_end_apply B j ((a.app j).hom x))).trans
    (map_zero (p.app j).hom)

theorem through_based : zeroLine X ≫ through B a p = zeroOn Y Δ[1] := by
  apply NatTrans.ext
  funext j t
  change (p.app j).hom ((contraction B).app j ((a.app j).hom 0, t)) = 0
  rw [map_zero, contraction_zero_apply, map_zero]

end Through
end GLCFoundations.PathExtension

namespace GLCFoundations.MappingFiber
open SimplicialModule ConnectiveFiber PathExtension CochainComplex
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
variable (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ}
variable (f : F ⟶ G) [HomologicalComplex.HasHomotopyCofiber f]

/-- On simplicial sets the two successive restrictions out of a cone
are based nullhomotopic via the path leg of the pullback. -/
def restrictionHomotopy : underlying (mappingModule k (mappingCone f) T) ⊗ Δ[1] ⟶
    underlying (mappingModule k F T) :=
  through (linearHomComplex k F T) (witness k T f)
    (Abelian.DoldKan.Γ.map (projection (𝟙 (linearHomComplex k F T))))

theorem restrictionHomotopy_start :
    endpoint (underlying (mappingModule k (mappingCone f) T)) 0 ≫ restrictionHomotopy k T f =
      underlyingMap (restrict k T (mappingCone.inr f)) ≫ underlyingMap (restrict k T f) := by
  unfold restrictionHomotopy
  rw [through_start]
  exact (sset_pullback k T f).w.symm

theorem restrictionHomotopy_end :
    endpoint (underlying (mappingModule k (mappingCone f) T)) 1 ≫ restrictionHomotopy k T f =
      zeroOn (mappingModule k F T) (underlying (mappingModule k (mappingCone f) T)) := by
  unfold restrictionHomotopy
  rw [through_end]

theorem restrictionHomotopy_based :
    zeroLine (mappingModule k (mappingCone f) T) ≫ restrictionHomotopy k T f =
      zeroOn (mappingModule k F T) Δ[1] := by
  unfold restrictionHomotopy
  rw [through_based]

end GLCFoundations.MappingFiber
