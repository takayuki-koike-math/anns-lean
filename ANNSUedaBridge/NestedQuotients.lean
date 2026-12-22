module

public import ANNSUedaBridge.DirectLimitLegs
public import ANNSUedaBridge.FiniteLimit
public import ANNSUedaBridge.LimitQuotient

/-! # ANNS IV.1.44. A topological presentation of limits of stage quotients by a two-term complex. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Differential
variable {B A : Sequence} (D : Differential B A) (L : Sequence)

/-- A presentation of the stage groups by the given cochain spaces. -/
structure Presentation where
  project : ∀ i,A.E i →ₗ[ℂ] L.E i
  quotient : ∀ i,IsQuotientMap (project i)
  compatible : ∀ i j (l : i ≤ j) x,project j (A.move i j l x) = L.move i j l (project i x)
  exact : ∀ i x,project i x = 0 ↔ ∃ b,D.d i b = x

namespace Presentation
variable {D L} (p : D.Presentation L)

def realization : D.Realization L.Limit where
  q i := (L.leg i).comp (p.project i)
  compat i j l x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,p.compatible,L.leg_move]
  onto z := by
    obtain ⟨i,x,rfl⟩ := L.represents z
    obtain ⟨y,rfl⟩ := (p.quotient i).surjective x
    exact ⟨i,y,rfl⟩
  exact_iff i x := by
    rw [LinearMap.comp_apply,L.leg_zero]
    exact exists_congr fun j => exists_congr fun l => by
      rw [← p.compatible,p.exact]
  continuous i := (L.continuous i).comp (p.quotient i).continuous
  final f hf := (L.final f).mpr fun i => (p.quotient i).continuous_iff.mpr (hf i)

def iso : D.Quot ≃L[ℂ] L.Limit := p.realization.iso

theorem iso_apply (i : ℕ) (x : A.E i) :
    p.iso (D.boundaries.mkQ (A.leg i x)) = L.leg i (p.project i x) :=
  p.realization.iso_apply i x

include p in
theorem separated (ha : A.FrechetStages) (hb : B.FrechetStages)
    [FiniteDimensional ℂ L.Limit] : T2Space L.Limit :=
  (D.finite_comparison ha hb (D.cokernelIso.trans p.iso)).1

end Presentation
end Differential
end
end ANNS.ChapterIV.JetTopology
