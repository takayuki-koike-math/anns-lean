module

public import ANNSUedaBridge.FormalPowerNear

/-! # ANNS IV.6.1–4 and IV.6.15. Local comparison of the two filtrations for singular complex spaces -/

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
variable {R : LocRingSpC} {J D : DefiningIdeal R} {U : Opens R.space}
  {x : R.space} {m n : ℕ}

/-- The inclusion on supports suffices in this direction. -/
theorem at_point (p : IsComplexSpace R) (hj : LocallyFinitelyGenerated J.asModule)
    (hd : LocallyFinitelyGenerated D.asModule) (d : D.support ⊆ J.support) (x : R.space) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝 x,(J.atPoint y)^n ≤ D.atPoint y := by
  obtain ⟨U,hx,m,s,hs⟩ := hj x
  have u : ∀ i,germAt R hx (s i).val ∈ (D.atPoint x).radical := by
    intro i
    rw [← sheaf_stalk p D hd]
    apply (vanishing_germ _ _).mpr
    have v : germAt R hx (s i).val ∈ (vanishing R J.support).atPoint x := by
      rw [sheaf_stalk p J hj]
      exact Ideal.le_radical (J.germ_mem hx (s i).property)
    filter_upwards [(vanishing_germ _ _).mp v] with y hy
    exact fun h k => hy h (d k)
  obtain ⟨n,hn⟩ := power_near (fun i => (s i).val) hx u Finset.univ
  refine ⟨n,?_⟩
  filter_upwards [U.isOpen.mem_nhds hx,hn] with y hy v
  rw [J.atPoint_span s hs hy]
  have t := v hy
  rw [Finset.coe_univ,Set.image_univ] at t
  exact t

end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
