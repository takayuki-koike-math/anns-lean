module

public import ANNSUedaBridge.HermanTraceWitness

/-! # ANNS III.3.11. Local obstructions can be tested by all analytic semiconjugacies. -/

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
variable {θ D s t u r R ε : ℝ} {V W : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ}
  {z w : ℂ} {x : ℝ} {g : Circle ≃ₜ Circle} {μ : Circle} {ℓ : Circle → Circle} {S : Set ℂ}
theorem local_obstruction_iff_trace :
    LocalObstruction θ ↔ ArbitrarilyClose θ NoTrace := by
  constructor
  · intro a d l δ h
    obtain ⟨V,F,p,t,_,_,u,_⟩ := trace_witness a l h
    have e : strip d ⊆ band d := fun z hz => (show |z.im| < d from hz).le
    exact ⟨V,F,p.number,p.hol.differentiableOn.mono e,p.real,fun z i => t z (e i),u⟩
  intro a d l δ h
  obtain ⟨V,F,p,t,e,o,u⟩ := a d l δ h
  exact ⟨V,F,p,t,e,o,u.not_conjugate θ⟩

theorem local_on_strip_excludes (a : LocalOnStrip θ r) (p : 0 < r) :
    ¬ LocalObstruction θ := by
  obtain ⟨ε,b,m⟩ := a
  intro t
  obtain ⟨V,F,n,u,v,w,o⟩ := local_obstruction_iff_trace.mp t r p ε b
  obtain ⟨k,s,_,c⟩ := m V F n u v w
  exact o _ k k.surjective c s

theorem InverseStep.local_iff (b : InverseStep D) (l : 1 ≤ D)
    (h : Irrational θ) (p : 0 < r) : LocalOnStrip θ r ↔ IsBrjuno θ := by
  refine ⟨fun q => ?_,fun n => local_on_strip h n p⟩
  by_contra v
  exact local_on_strip_excludes q p ((b.local_obstruction l h).mpr v)
end Herman
end
end ANNS.ChapterIII.Dynamics
