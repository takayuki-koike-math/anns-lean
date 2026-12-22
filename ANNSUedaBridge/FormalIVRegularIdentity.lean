module

public import ANNSUedaBridge.FormalIVModuloVanishing
public import ANNSUedaBridge.FormalIVRelativeConstancy
public import ANNS.ChapterIII.ConnectedRegularLocus

/-! # ANNS IV.2.14. Propagation of nonvanishing and the regular locus -/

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

def outside (R : LocRingSpC) (A : Set R.space) (f : Family R) : Set R.space :=
  {x | f x ∉ equationsOf R A x}

theorem regular_irreducible (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (z : x ∈ regularPart R A) : Branches.Irreducible R x (setGerm R x A) := by
  obtain ⟨n,t⟩ := regularPart_iff.mp z
  exact t.irreducible h (analytic_germ a x)

/-- The germ at a regular point is irreducible. Removing an analytic
proper subgerm leaves a dense set in a sufficiently small neighbourhood. -/
theorem Modulo.nonzero (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (i : Branches.Irreducible R x (setGerm R x A))
    (e : Modulo (equationsOf R A) f x) (u : x ∈ outside R A f) :
    ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ outside R A f := by
  obtain ⟨B,b,d⟩ := e.test
  have r : ¬ setGerm R x A ≤ setGerm R x B := fun l => u (d.self_of_nhds.mpr l)
  obtain ⟨V,v,_,_,t⟩ := regular_avoiding h a i b r univ_mem
  filter_upwards [V.isOpen.mem_nhds v,d] with y vy dy
  intro ay z
  obtain ⟨q,p,⟨w,s⟩,_⟩ := near_closure (t ⟨ay,vy⟩) (set_le.mp (dy.mp z))
  exact s (p (regularPart_sub a w))

theorem Modulo.stable (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (e : Modulo (equationsOf R A) f x) (z : x ∈ regularPart R A) :
    Stable (regularPart R A) (outside R A f) x := by
  by_cases w : f x ∈ equationsOf R A x
  · filter_upwards [e.member (finite_equations h a x) w] with y hy
    exact fun _ => iff_of_false (fun b => b hy) (fun b => b w)
  · filter_upwards [e.nonzero h a (regular_irreducible h a z) w] with y hy
    exact fun r => iff_of_true (hy (regularPart_sub a r)) w

end Frisch

end ANNS.ChapterIV.SteinLimit
