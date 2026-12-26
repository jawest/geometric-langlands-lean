import GLCHigherAdjacent
import GLCAmitsurSphereCycles

/-! A four-face criterion, with signs in ordinal order. The off-diagonal simplicial identity is category-generic even though HigherMoore.cls is field-specific. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurSphere
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}
variable (P : SimplicialObject (ModuleCat.{u} A))

theorem dup (x : spheres P) (i : Fin 3) (j : Fin 4) :
    face P j ((P.σ i).hom x.val) =
      if j = i.castSucc ∨ j = i.succ then x.val else 0 := by
  change (P.σ i ≫ P.δ j).hom x.val = _
  split
  · next h =>
      rcases h with rfl|rfl
      · rw [P.δ_comp_σ_self]; rfl
      · rw [P.δ_comp_σ_succ]; rfl
  · next h =>
      obtain ⟨s,r,e⟩ := GLCFoundations.HigherMoore.off (n:=1) P i j (not_or.mp h).1 (not_or.mp h).2
      rw [e]
      change (P.σ r).hom (D P s x.val) = 0
      rw [x.property s,map_zero]

def collar (y z w : spheres P) : P _⦋3⦌ :=
  (P.σ (0 : Fin 3)).hom (y-z+w).val + (P.σ (1 : Fin 3)).hom (z-w).val +
    (P.σ (2 : Fin 3)).hom w.val

theorem collar_faces (y z w : spheres P) :
    face P 0 (collar P y z w) = (y-z+w).val ∧
    face P 1 (collar P y z w) = y.val ∧
    face P 2 (collar P y z w) = z.val ∧
    face P 3 (collar P y z w) = w.val := by
  simp only [collar,map_add,dup]
  simp (config := { decide := true })

def tetra (x y z w : spheres P) : Prop :=
  ∃ t : P _⦋3⦌, face P 0 t = x.val ∧ face P 1 t = y.val ∧
    face P 2 t = z.val ∧ face P 3 t = w.val

theorem tetra_iff (x y z w : spheres P) :
    tetra P x y z w ↔ cls P x = cls P y - cls P z + cls P w := by
  rw [← map_sub,← map_add,← sub_eq_zero,← map_sub,bounds]
  obtain ⟨a,b,c,d⟩ := collar_faces P y z w
  constructor
  · rintro ⟨t,f,g,h,i⟩
    refine ⟨t - collar P y z w,by rw [map_sub,f,a]; rfl,?_⟩
    intro j
    rw [map_sub]
    fin_cases j
    · exact sub_eq_zero.mpr (g.trans b.symm)
    · exact sub_eq_zero.mpr (h.trans c.symm)
    · exact sub_eq_zero.mpr (i.trans d.symm)
  · rintro ⟨t,h₀,h⟩
    refine ⟨t + collar P y z w,?_,?_,?_,?_⟩
    · rw [map_add,h₀,a]
      exact sub_add_cancel _ _
    · rw [map_add,b,show face P 1 t = 0 from h 0,zero_add]
    · rw [map_add,c,show face P 2 t = 0 from h 1,zero_add]
    · rw [map_add,d,show face P 3 t = 0 from h 2,zero_add]

theorem relative (x y : spheres P) : cls P x = cls P y ↔ tetra P x y 0 0 := by
  rw [tetra_iff,map_zero,sub_zero,add_zero]

end GLCAmitsurSphere
