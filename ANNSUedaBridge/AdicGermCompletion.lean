module

public import ANNSUedaBridge.AdicPowerShift
public import ANNSUedaBridge.AdicTaylorMap

/-! # ANNS IV.2.22–24. The completion of the ring of germs, with any multiplicity, and the finite quotients -/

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

open scoped Classical
namespace AnalyticLine
open FormalPrinciple.Change.Tower ANNS.HolomorphicGerm PowerSeries

abbrev marked (c : ℂ) (k : ℕ) : Ideal (O c) := vanishing c ^ (k+1)

def series (c : ℂ) : Limit (vanishing c) ≃+* Series := (dense c).completion

def completed (c : ℂ) (k : ℕ) : Limit (marked c k) ≃+* Series :=
  (powerEquiv (vanishing c) k).trans (series c)

theorem series_of (c : ℂ) (a : O c) :
    series c (of (vanishing c) a) = taylor c a :=
  (dense c).completion_of a

theorem completed_of (c : ℂ) (k : ℕ) (a : O c) :
    completed c k (of (marked c k) a) = taylor c a := by
  change series c (powerEquiv (vanishing c) k _) = _
  rw [power_of,series_of]

def finite (c : ℂ) (k n : ℕ) :
    Jet (marked c k) n ≃+* Jet axis (index k n) :=
  (reindex (vanishing c) k n).trans ((dense c).jetEquiv _)

theorem finite_of (c : ℂ) (k n : ℕ) (a : O c) :
    finite c k n (take (marked c k) n a) =
      take axis (index k n) (taylor c a) := rfl

theorem completed_level (c : ℂ) (k n : ℕ) (x : Limit (marked c k)) :
    take axis (index k n) (completed c k x) =
      finite c k n (level (marked c k) n x) := by
  refine ((dense c).finite (powerEquiv (vanishing c) k x) _).trans ?_
  exact congrArg ((dense c).jetEquiv _) (power_level _ k n x)

end AnalyticLine
end
end ANNS.ChapterIV.JetTopology
