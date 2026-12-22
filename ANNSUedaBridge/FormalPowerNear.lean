module

public import ANNS.ChapterIII.StalkInclusions
public import ANNS.ChapterIII.SheafNullstellensatz

/-! # ANNS IV.6.1–4 and IV.6.15. Uniform comparison near each point of the common support -/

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

/-- If the germs of a finite list of functions lie in the radical at one
point, a single power of the generated ideal is contained nearby. -/
theorem power_near {ι : Type} (s : ι → Ringed.Sections R.space U) (hx : x ∈ U)
    (h : ∀ i,germAt R hx (s i) ∈ (D.atPoint x).radical) (t : Finset ι) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U,
      Ideal.span ((fun i => germAt R hy (s i)) '' (t : Set ι)) ^ n ≤ D.atPoint y := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1,Eventually.of_forall fun y hy => by simp⟩
  | @insert i t _ ih =>
    obtain ⟨k,hk⟩ := h i
    have v : germAt R hx ((s i)^k) ∈ D.atPoint x := by rwa [map_pow]
    obtain ⟨l,hl⟩ := ih
    refine ⟨k+l,?_⟩
    filter_upwards [StalkComparison.nearby D hx v,hl] with y a b
    intro hy
    rw [Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert]
    apply Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le _ (b hy))
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,← map_pow]
    exact a hy

end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
