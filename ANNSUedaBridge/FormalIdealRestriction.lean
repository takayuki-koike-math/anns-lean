module

public import ANNSUedaBridge.IdealPowerProjection
public import ANNS.ChapterIII.OpenVanishingIdeal
public import ANNS.ChapterIII.DivisorSectionPull

/-! # ANNS IV.6.15, arbitrary dimension. Mapping an arbitrary defining ideal into the reduced ideal on sublevels -/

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

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open RossiTest Coherence QuotientCoherence
namespace FormalPrinciple
attribute [local instance] has_ext
variable {R : LocRingSpC} {I : Type} {B : I → Opens R.space} {U V : Opens R.space}

open AlgebraicGeometry LocRingSpC LocalCoordinates
variable {J : DefiningIdeal R}
variable {Z : Set R.space} {μ : ℕ}

theorem vanishes_on_support (J : DefiningIdeal R) (p : R.space) :
    J.atPoint p ≤ (vanishing R J.support).atPoint p := by
  intro x hx
  obtain ⟨T,i,s,hs,rfl⟩ := (J.mem_atPoint x).mp hx
  apply (vanishing_germ (A:=J.support) i s).mpr
  filter_upwards with y
  intro hy h
  exact (R.value_eq_zero ⟨y,hy⟩ s).mpr
    (IsLocalRing.le_maximalIdeal (J.mem_support.mp h) (J.germ_mem hy hs))

theorem power_restrict {T : LocRingSpC} (f : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion f.val] (p : T.space)
    {v : LocalRing R (f.val.base p)} (hv : v ∈ (J.atPoint (f.val.base p))^μ)
    (z : J.support = Z) :
    localMap f p v ∈ ((vanishing T (f.val.base ⁻¹' Z)).atPoint p)^μ := by
  subst Z
  rw [← map_open,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (pow_le_pow_left' (vanishes_on_support J _) μ hv)

theorem pull_power {T : LocRingSpC} (f : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion f.val] {W : Opens T.space} (p : T.space) (hp : p ∈ W)
    (k : W ≤ Cartier.Pullback.pre f U) (s : Ringed.Sections R.space U)
    (hs : germAt R (x:=f.val.base p) (k hp) s ∈ (J.atPoint (f.val.base p))^μ)
    (z : J.support = Z) :
    germAt T hp (Cartier.Pullback.read f k s) ∈
      ((vanishing T (f.val.base ⁻¹' Z)).atPoint p)^μ := by
  rw [Cartier.Pullback.germ_read]
  exact power_restrict f p hs z

end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
