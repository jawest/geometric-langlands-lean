import GLCSpectralAttachment

/-!
# One stage of the semifree construction

Attach all cells to a map f. Surjectivity holds on cycles themselves.
The old stage maps to the new one with kernel in degree j cohomology
exactly the kernel of Hʲ(f). Fresh kernel classes can still occur.
-/

open CategoryTheory
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {X Y : DG k} (f : X ⟶ Y)

open scoped Classical

abbrev stepCells (a : Attachment f) := a

abbrev nextStage := attached (stepCells f)

abbrev stepIn : X ⟶ nextStage f := oldLeg (stepCells f)

abbrev stepMap : nextStage f ⟶ Y := attachDesc (stepCells f)

theorem step_triangle : stepIn f ≫ stepMap f = f := attachDesc_old _

theorem step_injective : Function.Injective (stepIn f).val :=
  fun _ _ h => congrArg Prod.fst h

theorem step_cycles (n : ℤ) (y : Y.V) (hy : y ∈ Y.M.gr n) (dy : Y.M.diff y = 0) :
    ∃ x ∈ (nextStage f).M.gr n, (nextStage f).M.diff x = 0 ∧ (stepMap f).val x = y := by
  let a : Attachment f := ⟨n,0,Submodule.zero_mem _,map_zero _,y,hy,dy.trans (map_zero _).symm⟩
  refine ⟨newGen (stepCells f) a, newGen_degree (stepCells f) a, ?_, attachDesc_new (stepCells f) a⟩
  exact (newGen_diff (stepCells f) a).trans (map_zero (stepIn f).val)

theorem step_surjective (n : ℤ) : Function.Surjective (hdegMap n (stepMap f)) := by
  intro b
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) b
  obtain ⟨hy,dy⟩ := (zdeg_iff n _).mp y.property
  obtain ⟨x,hx,dx,ex⟩ := step_cycles f n y.val hy dy
  let z : z0 (translated n (nextStage f)) := ⟨x,(zdeg_iff n _).mpr ⟨hx,dx⟩⟩
  refine ⟨Submodule.Quotient.mk z, ?_⟩
  have e : cycleMap ((translateFunctor n k).map (stepMap f)) z = y := Subtype.ext ex
  exact congrArg (Submodule.Quotient.mk (p := b0 _)) e

theorem step_kill (n : ℤ) (z : X.V) (hz : z ∈ X.M.gr n) (dz : X.M.diff z = 0)
    (y : Y.V) (hy : y ∈ Y.M.gr (n-1)) (dy : Y.M.diff y = f.val z) :
    ∃ t ∈ (nextStage f).M.gr (n-1),
      (nextStage f).M.diff t = (stepIn f).val z ∧ (stepMap f).val t = y := by
  let a : Attachment f := ⟨n-1,z,by simpa,dz,y,hy,dy⟩
  exact ⟨newGen (stepCells f) a, newGen_degree (stepCells f) a, newGen_diff (stepCells f) a, attachDesc_new (stepCells f) a⟩

theorem step_kernel (n : ℤ) :
    LinearMap.ker (hdegMap n (stepIn f)) = LinearMap.ker (hdegMap n f) := by
  ext b
  simp only [LinearMap.mem_ker]
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) b
  constructor
  · intro h
    have e := congrArg (hdegMap n (stepMap f)) h
    rw [map_zero] at e
    have he : hdegMap n (stepMap f) (hdegMap n (stepIn f) (Submodule.Quotient.mk x)) =
        hdegMap n f (Submodule.Quotient.mk x) := by
      conv => rhs; rw [← step_triangle f]
      rfl
    exact he.symm.trans e
  · intro h
    obtain ⟨y,hy,dy⟩ := (bdeg_iff n (cycleMap ((translateFunctor n k).map f) x)).mp
      ((Submodule.Quotient.mk_eq_zero _).mp h)
    obtain ⟨hx,dx⟩ := (zdeg_iff _ _).mp x.property
    obtain ⟨t,ht,dt,_⟩ := step_kill f n x.val hx dx y hy dy
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((bdeg_iff n (cycleMap ((translateFunctor n k).map (stepIn f)) x)).mpr ⟨t,ht,dt⟩)

end
end GLCSpectral
