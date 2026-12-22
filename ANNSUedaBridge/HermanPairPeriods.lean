module

public import ANNSUedaBridge.HermanPairRotation

/-! # ANNS III.3.11. A continuous displacement with two irrationally related periods is constant. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem two_periods {g : ℝ → ℝ} (e : Continuous g) (h : Irrational α)
    (a : Periodic g 1) (b : Periodic g α) (x : ℝ) : g x = g 0 := by
  let D : AddSubgroup ℝ :=
    { carrier := {t | Periodic g t}
      zero_mem' := fun t => by simp
      add_mem' := fun h k => Periodic.add_period h k
      neg_mem' := fun h => Periodic.neg h }
  have s : AddSubgroup.closure ({α, 1} : Set ℝ) ≤ D := by
    rw [AddSubgroup.closure_le, pair_subset_iff]
    exact ⟨b,a⟩
  have hd : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa only [div_one] using h)
  refine closure_minimal (t := {z | g z = g 0}) ?_ (isClosed_eq e continuous_const) (hd x)
  intro z hz
  have p : Periodic g z := s hz
  simpa only [zero_add,mem_ofPred_eq] using p 0
end Herman
end
end ANNS.ChapterIII.Dynamics
