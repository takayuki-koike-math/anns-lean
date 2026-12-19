module

public import ANNS.ChapterIII.GenericOnPrime
public import ANNS.ChapterIII.ReducedLelong

/-! # ANNS III.2.104. Generic point orders, including a section identically zero along the ambient component -/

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

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

open VanishingOrder Along Reduction Integration.Lelong
open Principal

theorem generic_regular (h : IsComplexManifold R) (P : Component R) :
    Generic R P (fun x ↦ x ∈ regularPart R P.val) := by
  obtain ⟨hd,hs⟩ := regular_dense (example_2_31_i h) P.property.1
  rw [parts P.property.1] at hs
  refine Generic.of_exception hs ⟨sdiff_subset,?_⟩ ?_
  · intro h'
    have he : regularPart R P.val = ∅ := eq_empty_of_forall_notMem fun _ hx ↦
      (h' (SmoothLocus.regularPart_sub P.property.1 hx)).2 hx
    obtain ⟨x,hx⟩ := P.nonempty
    have hh := hd hx
    rw [he,closure_empty] at hh
    exact hh
  rintro x ⟨hx,hn⟩
  exact by_contra fun hh ↦ hn ⟨hx,hh⟩

theorem Generic.all {ι : Type} [Fintype ι] {f : ι → R.space → Prop}
    (hh : ∀ i,Generic R P (f i)) (h : IsComplexManifold R) :
    Generic R P (fun x ↦ ∀ i,f i x) := by
  suffices hh' : ∀ s : Finset ι,Generic R P (fun x ↦ ∀ i ∈ s,f i x) by
    simpa using hh' Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (generic_regular h P).mono (fun _ _ _ ↦ by simp)
  | @insert i s _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (hh i).and ih

theorem generic_section (h : IsComplexManifold R) (P : Component R)
    (f : Sections R.space ⊤) :
    Generic R P (fun x ↦ pointOrder ((Along.Family.ofSection R f).germ x) = ord R P.val f) := by
  let F := Along.Family.ofSection R f
  have ha := hyper h P
  have hr := generic_regular h P
  by_cases he : exponent P.val F = ⊤
  · apply hr.mono
    intro x hx _
    change pointOrder (F.germ x) = exponent P.val F
    rw [he,(pointOrder_top h)]
    exact (exponent_eq_top ha).mp he x hx
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp he
  obtain ⟨hz,hs,_⟩ := proper_exceptional ha P.property.2.1 hk.symm
  have he' : Generic R P (fun x ↦ x ∈ P.val \ exceptional P.val F k) :=
    Generic.of_exception hz hs (fun _ h' ↦ h')
  exact (he'.and hr).mono (fun _ _ hh ↦ general_point ha hk.symm hh.1 hh.2)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
