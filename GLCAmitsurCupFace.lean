import GLCAmitsurCupWord

/-! Compare the differential on generators with all the actual
semilinear entries. No restriction to words of length at most two. -/
open CategoryTheory Simplicial
namespace GLCAmitsurCup
open GLCAmitsurWord
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}



def start (y : Maps B Y Z) : Maps B Y Z
  | _, _, nil _ => 0
  | _, _, cons a w => pre ((diagramOf B Y).map a) (y _ _ w)

def hd (y : Maps B Y Z) : Maps B Y Z := fun i => start y i - rest (y i)
def vd (p : Bool) (y : Maps B Y Z) : Maps B Y Z := fun i => signed p (y i)

theorem slot_rest {a : i ⟶ j} {x : Row B (stage B X i) Y j}
    (hx : slot a x) : slot a (rest x) := by
  intro k w
  induction w with
  | nil => rw [rest]; exact Submodule.zero_mem _
  | @cons j k l b w ih =>
    rw [rest,comp,← Category.assoc]
    refine Submodule.sub_mem _ ?_ (ih (slot_prefix hx b))
    cases w with
    | nil =>
      have h := hx _ (nil _)
      rw [comp,Category.comp_id] at h
      rw [merge,comp,Category.comp_id]
      exact along_post _ _ _ _ h
    | cons c v =>
      simpa only [merge,comp,Category.assoc] using hx _ (cons (b ≫ c) v)

theorem hd_legal {y : Maps B Y Z} (hy : Legal y) : Legal (hd y) := by
  intro i j w
  have t := slot_rest (init_slot hy i) j w
  rw [Category.id_comp] at t
  refine Submodule.sub_mem _ ?_ t
  cases w with
  | nil => exact Submodule.zero_mem _
  | cons a w => exact along_pre _ _ _ _ (hy _ _ w)

theorem vd_legal (p : Bool) {y : Maps B Y Z} (hy : Legal y) : Legal (vd p y) := by
  intro i j w
  change axis p (len w) (y i j w) ∈ _
  unfold axis
  split
  · exact along_vertical _ _ _ _ (hy _ _ _)
  · exact Submodule.neg_mem _ (along_vertical _ _ _ _ (hy _ _ _))

def pull (a : U ⟶ X) (x : Row B X Y i) : Row B U Y i :=
  fun _ w => pre a (x _ w)

theorem rest_pull (a : U ⟶ X) (x : Row B X Y i) :
    rest (pull a x) = pull a (rest x) := by
  funext j w
  induction w with
  | nil => simp [rest,pull]
  | @cons i j k b w ih =>
    have t : prefixRow b (pull a x) = pull a (prefixRow b x) := rfl
    have s : merge b (pull a x) k w = pre a (merge b x k w) := by
      cases w with
      | nil => funext m n; simp [merge,pull,pre,post,Category.assoc]
      | cons => rfl
    rw [rest,t,ih,s]
    simp only [pull,rest,map_sub]

theorem raw_D (p : Bool) {y : Maps B Y Z} (hy : Legal y) :
    mapD p y = hd y + vd p y := by
  have h : Legal (hd y + vd p y) := fun i j w =>
    Submodule.add_mem _ (hd_legal hy i j w) (vd_legal p hy i j w)
  rw [← extend_read h,mapD]
  apply congrArg extendRows
  funext i j w
  have t : readRows y i = pull (unitAt B Y i) (y i) := rfl
  have a : front (readRows y) i j w = pre (unitAt B Y i) (start y i j w) := by
    cases w with
    | nil => simp [front,start]
    | cons b w => exact first_face _ _ _
  have b : axis p (len w) (readRows y i j w) =
      pre (unitAt B Y i) (axis p (len w) (y i j w)) := by
    unfold axis
    split <;> simp [readRows,vert_pre]
  simp only [GLCAmitsurWord.total,hor,Pi.add_apply,Pi.sub_apply,a,signed,b]
  rw [t,rest_pull]
  simp only [pull,readRows,Pi.add_apply,hd,vd,signed,Pi.sub_apply,map_add,map_sub]

end
end GLCAmitsurCup
