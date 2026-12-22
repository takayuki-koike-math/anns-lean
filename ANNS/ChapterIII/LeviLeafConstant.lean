module

public import ANNS.ChapterIII.HypersurfaceUniqueness
public import ANNS.ChapterIII.DenseLeviLeaves
public import ANNS.ChapterIII.SpaceZeroSets

/-! # ANNS III.2.189. Constancy of all global holomorphic sections in the presence of dense Levi leaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.LeviLeaf

open ANNS.ChapterII ANNS.ChapterII.Ringed AnalyticGeometry AnalyticGeometry.Components
open ComplexTangent Hypersurface Defining Set Filter
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {M : Set X}
    {R : LocRingSpC} {P B : Set R.space}

variable [ConnectedSpace R.space]

theorem unique_section (a : IsComplexManifold R)
    (h : SmoothHypersurface a.chart.atlas P) (u : P.Nonempty)
    {s t : Sections R.space ⊤}
    (k : ∀ z ∈ P, R.value (U:=⊤) ⟨z,trivial⟩ s = R.value (U:=⊤) ⟨z,trivial⟩ t) :
    s = t := by
  let F := fun _ : Fin 1 => s - t
  have hs : P ⊆ ZeroSet (R:=R) F := by
    intro z hz
    rw [zeros_iff F trivial]
    intro i
    rw [show F i = s - t from rfl,map_sub,k _ hz,sub_self]
  have he := on_analytic a h u (analytic_zeroSet F) hs
  refine (a.chart.sections ⊤).injective (Subtype.ext (funext fun z => ?_))
  rw [a.chart.sections_value,a.chart.sections_value]
  have hz := (zeros_iff F z.property).mp (show z.val ∈ ZeroSet (R:=R) F by rw [he];trivial) 0
  rwa [show F 0 = s - t from rfl,map_sub,sub_eq_zero] at hz

theorem section_eq (a : IsComplexManifold R)
    (h : SmoothHypersurface a.chart.atlas P) (u : P.Nonempty)
    (k : IsCompact P) (d : ∀ x ∈ P, DenseLeaf a.chart.atlas P x)
    (s : Sections R.space ⊤) : ∃ t : ℂ, s = constants R.space R.scalar ⊤ t := by
  let g := a.chart.sections ⊤ s
  obtain ⟨t,hg⟩ := on_compact k u d (f:=Atlas.extend (A:=a.chart.atlas) g)
    (fun _ => Atlas.extend_good _ trivial)
  refine ⟨t,unique_section a h u (fun z hz => ?_)⟩
  rw [R.value_const,← a.chart.sections_value]
  exact (Atlas.extend_eq (A:=a.chart.atlas) g ⟨z,trivial⟩).symm.trans (hg _ hz)

/-- In particular this applies to a Levi-flat hypersurface whose Levi leaves are dense.
The leaf hypothesis itself supplies the integral immersions used in the proof. -/
theorem constants_bijective (a : IsComplexManifold R)
    (h : SmoothHypersurface a.chart.atlas P) (u : P.Nonempty)
    (k : IsCompact P) (d : ∀ x ∈ P, DenseLeaf a.chart.atlas P x) :
    Function.Bijective (constants R.space R.scalar ⊤) := by
  constructor
  · obtain ⟨x,_⟩ := u
    intro z w e
    have j := congrArg (R.value (U:=⊤) ⟨x,trivial⟩) e
    rwa [R.value_const,R.value_const] at j
  intro s
  obtain ⟨t,e⟩ := section_eq a h u k d s
  exact ⟨t,e.symm⟩

end ANNS.ChapterIII.ComplexGeometry.LeviLeaf
