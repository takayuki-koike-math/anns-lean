module

public import ANNSUedaBridge.FormalIVRegularAdherence

/-! # ANNS IV.2.14. Uniform ideal membership along an analytic subspace -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open Along Branches Reduction SmoothLocus
variable {A B : Set R.space} {f : Family R}

/-- Irreducibility is used at x and at regular points. No irreducibility
assumption at nearby singular points is imposed. -/
theorem vanishing_uniform (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (i : Branches.Irreducible R x (setGerm R x A))
    (r : Propagates K (regularPart R A) x) (p : x ∈ K) :
    UniformAt K (equationsOf R A) x := by
  intro W w
  obtain ⟨V,v,t⟩ := r W w
  have d := dense_near h a i
  refine ⟨(V ∩ W) ∩ _,inter_mem (inter_mem v w) d,?_⟩
  intro f b e y ky vy
  have g (z) (kz : z ∈ K) (u : z ∈ W) :
      ∀ᶠ q in 𝓝 z, q ∈ regularPart R A → Stable (regularPart R A) (outside R A f) q :=
    (b z kz u).eventually.mono fun _ m => m.stable h a
  exact (b y ky vy.1.2).of_not_closure a vy.2
    (t _ g ((b x p (mem_of_mem_nhds w)).not_closure h a e) y ky vy.1.1)

end Frisch

end ANNS.ChapterIV.SteinLimit
