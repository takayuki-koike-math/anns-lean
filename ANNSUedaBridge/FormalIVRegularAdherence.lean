module

public import ANNSUedaBridge.FormalIVRegularIdentity

/-! # ANNS IV.2.14. A test by the closure of nonzero germs on the regular part -/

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

theorem Modulo.not_closure (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (e : Modulo (equationsOf R A) f x) (v : f x ∈ equationsOf R A x) :
    x ∉ closure (regularPart R A ∩ outside R A f) := by
  intro r
  obtain ⟨z,hz,_,nz⟩ := near_closure r (e.member (finite_equations h a x) v)
  exact nz hz

/-- A germ vanishing on the nearby regular part vanishes on the entire
analytic subset. The test also applies to classes modulo its ideal. -/
theorem Modulo.of_not_closure (a : AnalyticSubset R A)
    (d : setGerm R x A ≤ setGerm R x (closure (regularPart R A)))
    (e : Modulo (equationsOf R A) f x)
    (r : x ∉ closure (regularPart R A ∩ outside R A f)) : f x ∈ equationsOf R A x := by
  obtain ⟨B,b,t⟩ := e.test
  have z : setGerm R x (regularPart R A) ≤ setGerm R x B := by
    apply set_le.mpr
    filter_upwards [t,isClosed_closure.isOpen_compl.mem_nhds r] with y hy q
    intro ry
    have c : f y ∈ equationsOf R A y := by
      by_contra w
      exact q (subset_closure ⟨ry,w⟩)
    exact (set_le.mp (hy.mp c)).self_of_nhds (regularPart_sub a ry)
  have m := closure_le z
  rw [b.closure] at m
  exact t.self_of_nhds.mpr (d.trans m)

theorem dense_near (h : IsComplexSpace R) (a : AnalyticSubset R A)
    (i : Branches.Irreducible R x (setGerm R x A)) :
    ∀ᶠ y in 𝓝 x, setGerm R y A ≤ setGerm R y (closure (regularPart R A)) := by
  obtain ⟨V,v,_,_,s⟩ := regular_neighbourhoods h a i univ_mem
  filter_upwards [V.isOpen.mem_nhds v] with y hy
  apply set_le.mpr
  filter_upwards [V.isOpen.mem_nhds hy] with z hz
  exact fun u => closure_mono inter_subset_left (s ⟨u,hz⟩)

end Frisch

end ANNS.ChapterIV.SteinLimit
