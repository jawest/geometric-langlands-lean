import GLCFlagAssembly
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

abbrev Entry (D : Finset J ⥤ Kan.{u}) (n : ℕ) := Σ a : nerve.{u} _⦋n⦌, Grid D a

def restrictEntry (g : ⦋m⦌ ⟶ ⦋n⦌) (w : Entry D n) : Entry D m :=
  encode ((build w.2).pull g)

/-- Restriction on the parameter side acts on just the second flag. -/
theorem restrict_run (g : ⦋m⦌ ⟶ ⦋n⦌) (w : Entry D n) (d : Word J p) {j : V.{u} m}
    (u : (Right.leg i).obj t) (v : (link j).obj t) :
    (((restrictEntry g w).2.atVertex j).run d i).app t (u,v) =
      ((w.2.atVertex (act g j)).run d i).app t (u,Bridge.Cell.pushed g v) := by
  have h := read_natural (build w.2) d (𝟙 ⦋p⦌) g u v
  rw [send_id] at h
  change (read ((build w.2).pull g) d i j).app t (u,v) =
    (((view (build w.2)).atVertex (act g j)).run d i).app t (u,Bridge.Cell.pushed g v) at h
  rw [view_build] at h
  exact h

theorem restrict_encode (c : Data D n) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    restrictEntry g (encode c) = encode (c.pull g) := by
  change encode ((build (view c)).pull g) = _
  rw [build_view]

def entries (D : Finset J ⥤ Kan.{u}) : SSet.{u+1} where
  obj t := Entry D t.unop.len
  map θ := restrictEntry (arr θ.unop)
  map_id t := by
    funext w
    obtain ⟨c,rfl⟩ := (encode (D := D) (n := t.unop.len)).surjective w
    rw [restrict_encode]
    exact congrArg encode (FunctorToTypes.map_id_apply (under (diagram D)) c)
  map_comp {t} _ _ θ ψ := by
    funext w
    obtain ⟨c,rfl⟩ := (encode (D := D) (n := t.unop.len)).surjective w
    change restrictEntry (arr (θ ≫ ψ).unop) (encode c) =
      restrictEntry (arr ψ.unop) (restrictEntry (arr θ.unop) (encode c))
    rw [restrict_encode,restrict_encode,restrict_encode]
    exact congrArg encode (FunctorToTypes.map_comp_apply (under (diagram D)) θ ψ c)

def flagIso : under (diagram D) ≅ entries D :=
  NatIso.ofComponents (fun _ => Equiv.toIso encode) (by
    intro s t θ
    funext c
    exact (restrict_encode c (arr θ.unop)).symm)

variable (b z : Data D 0)
abbrev Maps := Right.space (S := under (diagram D)) b z
abbrev Flags := Right.space (S := entries D) (encode b) (encode z)

def comparison : Maps b z ≅ Flags b z :=
  NatIso.ofComponents (fun t => Equiv.toIso {
    toFun := fun x => ⟨encode x.val, by
      constructor
      · change restrictEntry (Right.initial _) (encode _) = restrictEntry _ (encode b)
        rw [restrict_encode,restrict_encode]
        exact congrArg encode x.property.1
      change restrictEntry (Right.tip _) (encode _) = encode z
      rw [restrict_encode]
      exact congrArg encode x.property.2⟩
    invFun := fun y => ⟨encode.symm y.val, by
      obtain ⟨y,h⟩ := y
      obtain ⟨c,rfl⟩ := (encode (D := D) (n := t.unop.len+1)).surjective y
      change restrictEntry (Right.initial _) (encode c) = restrictEntry _ (encode b) ∧
        restrictEntry (Right.tip _) (encode c) = encode z at h
      rw [restrict_encode,restrict_encode,restrict_encode] at h
      dsimp only
      erw [encode.symm_apply_apply c]
      exact ⟨encode.injective h.1,encode.injective h.2⟩⟩
    left_inv x := Subtype.ext (encode.symm_apply_apply x.val)
    right_inv y := Subtype.ext (encode.apply_symm_apply y.val) }) (by
      intro s t θ
      funext x
      exact Subtype.ext (restrict_encode x.val (Right.extend (arr θ.unop))).symm)

end GLCFoundations.Spaces.Subsets
