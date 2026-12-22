module

public import ANNSUedaBridge.FormalSpaceIntrinsicImage
public import ANNSUedaBridge.AdicSheafCanonical

/-! # ANNS IV.2.18. Intrinsic powers are locally cofinal in the kernels of finite reduction -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable (h : IsComplexSpace R) (hj : J.IsCoherent)

include h hj

theorem intrinsic_of_radical (p : J.base) (r : (J.atPoint p.val).IsRadical) (n : ℕ) :
    (vanishingIdeal J p)^(n+1) ≤ RingHom.ker (reduction J p n) := by
  rw [intrinsic_power h hj, sheaf_stalk h J hj.1, r.radical]

theorem intrinsic_eq_ker (p : J.base) (r : (J.atPoint p.val).IsRadical) :
    vanishingIdeal J p = RingHom.ker (reduction J p 0) := by
  refine le_antisymm ?_ (at_intrinsic J h hj p 0)
  simpa using intrinsic_of_radical h hj p r 0

theorem intrinsic_near (p : J.base) (n : ℕ) :
    ∃ m : ℕ, ∀ᶠ q in 𝓝 p, (vanishingIdeal J q)^(m+1) ≤ RingHom.ker (reduction J q n) := by
  have hs := AnalyticGeometry.analytic_support J hj.1
  obtain ⟨m,hm⟩ := Model.power
    (Model.finer h (theorem_2_163 h hs) hj (support_vanishing hs)) p.val n
  refine ⟨m,?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually hm] with q e
  exact (intrinsic_power h hj q n _).mpr e

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
