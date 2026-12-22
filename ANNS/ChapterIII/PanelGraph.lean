module

public import ANNS.ChapterIII.PanelStrict
public import ANNS.ChapterIII.CrossingAxes
public import ANNS.ChapterIII.UnchangedLocus

/-! # ANNS III.2.73. Graph branches and coordinate lines, including points where they meet the exceptional axis. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

def graph (k : ℕ) := {w : H 2 | w 1 ^ k = w 0}
def parallel (j : Fin 2) (c : ℂ) := {w : H 2 | w j = c}

theorem pair_continuous {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ (![f t,g t] : H 2)) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact hf
  exact hg

theorem graph_part (i : Fin 2) (k : ℕ) : Part i (graph k) := by
  apply Part.param (isClosed_eq ((continuous_apply 1).pow k) (continuous_apply 0))
    (fun t ↦ ![t ^ k,t]) (pair_continuous (continuous_id.pow k) continuous_id)
  · intro t ht
    refine ⟨rfl,?_⟩
    fin_cases i
    · exact pow_ne_zero k ht
    exact ht
  intro z hz
  exact ⟨z 1,pair_ext hz rfl⟩

theorem horizontal (c : ℂ) : Part 0 (parallel 1 c) := by
  apply Part.param (isClosed_eq (continuous_apply 1) continuous_const)
    (fun t ↦ ![t,c]) (pair_continuous continuous_id continuous_const)
  · exact fun _ ht ↦ ⟨rfl,ht⟩
  exact fun z hz ↦ ⟨z 0,pair_ext rfl (Eq.symm hz)⟩

theorem vertical (c : ℂ) : Part 1 (parallel 0 c) := by
  apply Part.param (isClosed_eq (continuous_apply 0) continuous_const)
    (fun t ↦ ![c,t]) (pair_continuous continuous_const continuous_id)
  · exact fun _ ht ↦ ⟨rfl,ht⟩
  exact fun z hz ↦ ⟨z 1,pair_ext (Eq.symm hz) rfl⟩

theorem none_part (i : Fin 2) : Part i ∅ := ⟨isClosed_empty,fun _ h ↦ h.elim⟩

open Crossings

theorem smooth_axis (b : Panel M) (i : Fin 2) {G : Set M.object.space}
    (h : ∀ w, b.loc w ∈ G ↔ w i = 0) (z : H 2) (hz : b.loc z ∈ G) :
    SmoothLocus.At M.object G (b.loc z) 1 := by
  have he : b.incl.val.base ⁻¹' G = Node.axis i := Set.ext h
  apply SmoothLocus.open_image (R := Node.A.object) (x := z) b.incl G
  rw [he]
  exact axis_smooth i _ ((h z).mp hz)

theorem normal_axis (b : Panel M) (i : Fin 2) {G : Set M.object.space}
    (h : ∀ w, b.loc w ∈ G ↔ w i = 0) (z : H 2) (hz : b.loc z ∈ G) :
    NormalAt M.object G (b.loc z) := by
  apply NormalAt.open_image (R := Node.A.object) (x := z) b.incl
  have he : b.incl.val.base ⁻¹' G = arrangement {i} := Set.ext fun w ↦ by
    exact (h w).trans ⟨fun hh ↦ ⟨i,Finset.mem_singleton_self _,hh⟩,by
      rintro ⟨j,hj,hj'⟩
      obtain rfl := Finset.mem_singleton.mp hj
      exact hj'⟩
  rw [he]
  exact coordinates_normal _ z ⟨i,Finset.mem_singleton_self _,(h z).mp hz⟩

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
