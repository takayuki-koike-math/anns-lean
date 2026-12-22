module

public import ANNSUedaBridge.PerezDiscLimitOrbits
public import ANNSUedaBridge.PerezInvariantCompactum

/-! # Keeping the approximation data in III.3.18 for the comparison in (266) -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez

variable {f : OpenPartialHomeomorph ℂ ℂ} {U : Set ℂ} {θ : ℝ}

/-- Choose the compactum and the approximating discs simultaneously. -/
theorem compactum_with_disc_limit (hu : Admissible f U) (hd : deriv f 0 = multiplier θ) :
    ∃ K, SiegelCompactum f K ∧ K ⊆ closure U ∧ (K ∩ frontier U).Nonempty ∧
      DiscLimit f U θ K := by
  obtain ⟨β,φ,R,A,L,t,w,e,hk,hc,hb⟩ := disc_limit hu hd
  refine ⟨fill L,hk,hc,hb,β,A,L,t,e,rfl,?_⟩
  intro i
  exact ⟨(w i).compactum,(w i).contained,(w i).hits,φ i,R i,(w i).disc,(w i).filled_eq⟩

/-- Equation (266) for the compactum constructed from the quadratic angles. -/
theorem compactum_with_external_angle (hu : Admissible f U) (hd : deriv f 0 = multiplier θ) :
    ∃ K, SiegelCompactum f K ∧ K ⊆ closure U ∧ (K ∩ frontier U).Nonempty ∧
      ExternalAngle f K θ := by
  obtain ⟨K,hk,hc,hb,h⟩ := compactum_with_disc_limit hu hd
  exact ⟨K,hk,hc,hb,h.external_angle hu hk hc⟩

end ANNS.ChapterIII.Dynamics.Perez
