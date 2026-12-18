module

public import ANNS.ChapterIII.PanelGraph

/-! # ANNS III.2.73. Normality and smoothness in a translated plane chart. -/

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

open Crossings

variable (b : Panel M) {G : Set M.object.space} {z : H 2}

def shifted (v : H 2) : Panel M where
  e := b.e.trans (Atlas.translate v)
  admitted := admits_shift b.admitted v
  full := by
    rw [OpenPartialHomeomorph.trans_target,b.full,preimage_univ,inter_univ]
    rfl

theorem smooth_parallel (i : Fin 2) (c : ℂ) (he : ∀ w, b.loc w ∈ G ↔ w i = c)
    (hz : b.loc z ∈ G) : SmoothLocus.At M.object G (b.loc z) 1 := by
  have h : (b.shifted z).loc 0 = b.loc z := congrArg b.loc (zero_add z)
  rw [← h]
  apply (b.shifted z).smooth_axis i _ _ (h.symm ▸ hz)
  intro w
  change b.loc (w + z) ∈ G ↔ _
  rw [he,Pi.add_apply,(he z).mp hz,add_eq_right]

theorem normal_in (s : Finset (Fin 2)) (hs : s.Nonempty)
    (h : ∀ᶠ w in 𝓝 z, b.loc w ∈ G ↔ ∃ i ∈ s, w i = z i) :
    NormalAt M.object G (b.loc z) := by
  let D : Opens (H 2) := ⊤
  let p : D := ⟨z,trivial⟩
  refine ⟨⟨2,D,Euclidean.incl D ≫ b.incl,comp_open _ _,p,rfl⟩,s,hs,?_⟩
  exact (continuous_subtypeVal.tendsto p).eventually h

theorem normal_lines {i j : Fin 2}
    (he : ∀ w, b.loc w ∈ G ↔ w i = 0 ∨ w j = 0 ∨ w j = 1)
    (hz : z i = 0) : NormalAt M.object G (b.loc z) := by
  by_cases h : z j = 0 ∨ z j = 1
  · apply b.normal_in {i,j} ⟨i,Finset.mem_insert_self _ _⟩
    rcases h with h|h
    · filter_upwards [(continuous_apply j).continuousAt.eventually_ne (x := z)
        (show z j ≠ 1 by rw [h];exact zero_ne_one)] with w hw
      simp only [he,Finset.mem_insert,Finset.mem_singleton,or_iff_left hw]
      aesop
    filter_upwards [(continuous_apply j).continuousAt.eventually_ne (x := z)
      (show z j ≠ 0 by rw [h];exact one_ne_zero)] with w hw
    simp only [he,Finset.mem_insert,Finset.mem_singleton,or_iff_right hw]
    aesop
  apply b.normal_in {i} (Finset.singleton_nonempty _)
  rw [not_or] at h
  filter_upwards [(continuous_apply j).continuousAt.eventually_ne (x := z) h.1,
    (continuous_apply j).continuousAt.eventually_ne (x := z) h.2] with w hw he'
  simp only [he,hz,Finset.mem_singleton,exists_eq_left,or_iff_left he',or_iff_left hw]

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
