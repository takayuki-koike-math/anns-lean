module

public import ANNS.ChapterIII.CrossingDivisor
public import ANNS.ChapterIII.DomainInclusion
public import ANNS.ChapterIII.NodeSmoothLocus
public import ANNS.ChapterIII.MonomialDivisor

/-! # ANNS III.2.69. The coordinate arrangement is normal at each point. The plane axes are globally smooth. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Atlas

def arrangement (s : Finset (Fin n)) : Set (H n) :=
  {z | ∃ i ∈ s, z i = 0}

theorem coordinates_normal (s : Finset (Fin n)) (z : H n) (hz : z ∈ arrangement s) :
    NormalAt (plain n).object (arrangement s) z := by
  let V : Opens (H n) := ⊤
  let p : V := ⟨z,trivial⟩
  let w := s.filter (fun j ↦ z j = 0)
  obtain ⟨j,hj,hz⟩ := hz
  refine ⟨⟨n,V,Euclidean.incl V,inferInstance,p,rfl⟩,w,⟨j,Finset.mem_filter.mpr ⟨hj,hz⟩⟩,?_⟩
  have he (k : Fin n) : ∀ᶠ q in 𝓝 p, q.val k = 0 → z k = 0 := by
    by_cases h : z k = 0
    · exact Eventually.of_forall fun _ _ ↦ h
    have h' : Continuous (fun q : V ↦ q.val k) := (continuous_apply k).comp continuous_subtypeVal
    filter_upwards [h'.continuousAt.eventually_ne (x := p) h] with q hq e
    exact (hq e).elim
  change ∀ᶠ q in 𝓝 p, (∃ i ∈ s, q.val i = 0) ↔ ∃ i ∈ w, q.val i = z i
  filter_upwards [eventually_all.mpr he] with q hq
  constructor
  · rintro ⟨i,hi,eq⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hq i eq⟩,eq.trans (hq i eq).symm⟩
  rintro ⟨i,hi,eq⟩
  obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
  exact ⟨i,hi,eq.trans ht⟩

theorem axes_eq : Node.axis 0 ∪ Node.axis 1 = arrangement Finset.univ := by
  ext z
  simp [arrangement,Fin.exists_fin_two,Node.axis]

theorem axis_smooth (i : Fin 2) (x : H 2) (hx : x ∈ Node.axis i) :
    SmoothLocus.At Node.A.object (Node.axis i) x 1 := by
  unfold SmoothLocus.At
  rw [atlas_vanishing]
  exact ⟨⟨x,(Node.axis_support i).ge hx⟩,rfl,Node.axis_pure i _⟩

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
