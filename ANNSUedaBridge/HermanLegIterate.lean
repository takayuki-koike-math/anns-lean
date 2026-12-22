module

public import ANNSUedaBridge.HermanLegReturn

/-! # ANNS III.3.11. The total number of steps is the difference of the endpoint floors. -/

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
open CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem OrbitReturn.iterate (a : OrbitReturn F G K t u)
    (b : BandLift V F s) (c : BandLift W G r) (l : t ≤ s) (j : u ≤ r)
    (v : ∀ i ≤ q, F^[i] z ∈ band t) :
    ∃ k : ℕ, (k:ℤ) + ⌊z.re⌋ = ⌊(F^[q] z).re⌋ ∧
      Leg G u (K (reduceUnit (F^[q] z))) (K (reduceUnit z)+q) k := by
  induction q with
  | zero =>
    refine ⟨0,by simp,?_⟩
    rw [Nat.cast_zero,add_zero,iterate_zero_apply]
    exact Leg.nil (a.start _ (reduceUnit_unit _) (reduceUnit_band (v 0 le_rfl)))
  | succ q ih =>
    obtain ⟨k,p,h⟩ := ih (fun i t => v i (Nat.le.step t))
    have w := v (q+1) le_rfl
    rw [iterate_succ_apply'] at w
    obtain ⟨n,d,y⟩ := a.one_step b l (v q (Nat.le_succ _)) w
    rw [iterate_succ_apply']
    refine ⟨n+k,by rw [Nat.cast_add,add_assoc,p,d],?_⟩
    have m := h.translate c j 1
    rw [Int.cast_one,add_assoc] at m
    rw [Nat.cast_succ]
    exact y.append m
end Herman
end
end ANNS.ChapterIII.Dynamics
