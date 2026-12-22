module

public import ANNSUedaBridge.AdicHolFiltration
public import ANNSUedaBridge.AdicHolCounterexample

/-! # ANNS IV.2.20–24. Strict inclusion in the transverse adic completion despite all finite isomorphisms -/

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

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

open FormalPrinciple.Change.Tower

theorem dense (c : ℂ) : DenseMap (ideal c) (transverse c) (compare c) :=
  ⟨orders,approximate⟩

theorem transverse_complete (c : ℂ) : IsAdicComplete (transverse c) (PowerSeries (O c)) := by
  unfold transverse
  infer_instance

attribute [local instance] transverse_complete

def completion (c : ℂ) : Limit (ideal c) ≃+* PowerSeries (O c) :=
  (dense c).completion

theorem completion_of (c : ℂ) (x : formal.stalk c) :
    completion c (of (ideal c) x) = compare c x :=
  (dense c).completion_of x

theorem each_finite (c : ℂ) (n : ℕ) :
    Nonempty (Jet (ideal c) n ≃+* Jet (transverse c) n) :=
  ⟨(dense c).jetEquiv n⟩

theorem separated (c : ℂ) : Injective (of (ideal c)) := by
  intro x y e
  apply compare_injective
  rw [← completion_of,← completion_of,e]

theorem not_complete : ¬ Surjective (of (ideal 0)) := by
  intro h
  obtain ⟨x,e⟩ := h ((completion 0).symm poles)
  apply omitted
  exact ⟨x,by rw [← completion_of,e,RingEquiv.apply_symm_apply]⟩

theorem not_precomplete : ¬ IsPrecomplete (ideal 0) (formal.stalk 0) :=
  fun _ => not_complete (complete (ideal 0))

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
