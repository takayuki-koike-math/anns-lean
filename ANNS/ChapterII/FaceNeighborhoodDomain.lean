module

public import ANNS.ChapterII.FaceNeighborhoodMass
public import ANNS.ChapterII.FaceNeighborhoodContinuity

/-! # ANNS II.3.117. Continuity of the mass and of the normalized coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}

theorem continuous_cut (i : ι) : Continuous (fun x : realization K ↦ cut Δ x i) :=
  (((continuous_apply i).comp continuous_subtypeVal).sub (continuous_height Δ)).max
    continuous_const

/-- Finite sums near x suffice since the tail is bounded by the missing barycentric mass. -/
theorem continuous_mass : Continuous (mass (K := K) Δ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨s,_,hx⟩ := x.property
  have hl : Continuous (fun y : realization K ↦ ∑ i ∈ s, cut Δ y i) :=
    continuous_finsetSum _ (fun i _ ↦ continuous_cut Δ i)
  have hr : Continuous (fun y : realization K ↦ (∑ i ∈ s, cut Δ y i) +
      (1 - ∑ i ∈ s, y.val i)) :=
    hl.add (continuous_const.sub (continuous_finsetSum _
      (fun i _ ↦ (continuous_apply i).comp continuous_subtypeVal)))
  have l : Tendsto (fun y : realization K ↦ ∑ i ∈ s, cut Δ y i) (𝓝 x) (𝓝 (mass Δ x)) := by
    rw [mass_face Δ hx]
    exact hl.continuousAt
  have r : Tendsto (fun y : realization K ↦ (∑ i ∈ s, cut Δ y i) +
      (1 - ∑ i ∈ s, y.val i)) (𝓝 x) (𝓝 (mass Δ x)) := by
    simpa only [hx.2.2,sub_self,add_zero,mass_face Δ hx] using (hr.continuousAt (x := x)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l r
    (fun y ↦ (mass_bounds Δ s y).1) (fun y ↦ (mass_bounds Δ s y).2)

def domain (K : PreAbstractSimplicialComplex ι) (Δ : Set (Finset ι)) :
    Set (realization K) := {x | 0 < mass Δ x}

theorem isOpen_domain : IsOpen (domain K Δ) :=
  isOpen_lt continuous_const (continuous_mass Δ)

theorem subset_domain : carrier K Δ ⊆ domain K Δ := by
  intro x hx
  change 0 < mass Δ x
  rw [mass_fixed Δ hx]
  exact one_pos

def normalized (x : realization K) (i : ι) := cut Δ x i / mass Δ x

theorem continuous_normalized :
    Continuous (fun x : domain K Δ ↦ normalized Δ x.val) :=
  continuous_pi fun i ↦ ((continuous_cut Δ i).comp continuous_subtypeVal).div
    ((continuous_mass Δ).comp continuous_subtypeVal) (fun x ↦
      (show 0 < mass Δ x.val from x.property).ne')

end ANNS.ChapterII.FaceNeighborhood
