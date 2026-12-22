module

public import ANNS.ChapterIII.RadialNeighborhoods
public import ANNS.ChapterI.TubularNeighborhood

/-! # I.8.4 and III.2.56 for a smooth embedded submanifold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 65536

open Set Function Filter TopologicalSpace Topology
open scoped Classical unitInterval ContDiff Manifold

namespace ANNS.ChapterIII.Triangulations

open ComplexGeometry.AnalyticGeometry ANNS.NormalTube ANNS.NormalGeometry

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {S : Set M} [ChartedSpace F S]

local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
local notation "JRT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) JT)
local notation "incl" => (Subtype.val : S → M)


theorem dilate_joint : Continuous (fun p : ℝ × TM => dilate p.1 p.2) := by
  have h : ContMDiff JRT JT ∞ (fun p : ℝ × TM => dilate p.1 p.2) := by
    intro z
    obtain ⟨ha,hb⟩ := Bundle.contMDiffAt_totalSpace_iff.mp
      (show ContMDiffAt JRT JT ∞ (Prod.snd : ℝ × TM → TM) z from contMDiff_snd.contMDiffAt)
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨ha,?_⟩
    have hc : ContMDiffAt JRT 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × TM → ℝ) z :=
      contMDiff_fst.contMDiffAt
    apply (hc.smul hb).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro w
    simp only [dilate,TangentBundle.trivializationAt_apply,map_smul]
    rfl
  exact h.continuous

variable [FiniteDimensional ℝ E] {g : NativeMetric E M} [T2Space M]

def normal_model (N : Neighborhood g F incl) (d : S) :
    Radial S (normalSet g F incl) where
  chart := N.toChart (zeroSection g F incl d)
  scale t z := rescale t.val z
  continuous := by
    have hc : Continuous (fun p : I × normalSet g F incl => ((p.1 : ℝ),p.2.val.2)) :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.snd.comp continuous_snd)
    exact ((continuous_subtypeVal.fst.comp continuous_snd).prodMk
      (dilate_joint.comp hc)).subtype_mk _
  one z := by
    apply Subtype.ext
    change ((z.val.1,⟨z.val.2.proj,(1:ℝ) • z.val.2.snd⟩) : S × TM) = _
    rw [one_smul]
  mul s t z := by
    apply Subtype.ext
    change ((z.val.1,⟨z.val.2.proj,s.val • t.val • z.val.2.snd⟩) : S × TM) =
      ((z.val.1,⟨z.val.2.proj,(s.val * t.val) • z.val.2.snd⟩) : S × TM)
    rw [mul_smul]
  zero z := by
    change onNormal g F incl (rescale 0 z) ∈ S
    rw [rescale_zero,Neighborhood.on_zero]
    exact z.val.1.property
  fixes x hx := by
    let y : S := ⟨x,hx⟩
    refine ⟨zeroSection g F incl y,N.contains y,Neighborhood.on_zero y,?_⟩
    intro t
    apply Subtype.ext
    simp only [rescale,dilate,zeroSection,zeroVector,smul_zero]

theorem smooth_neighborhoods [FiniteDimensional ℝ F]
    [SigmaCompactSpace M] [IsManifold 𝓘(ℝ,F) ∞ S]
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ incl) :
    Neighborhoods S := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact neighborhoods_of_open (h ▸ isOpen_empty)
  obtain ⟨G,N,_⟩ := tubular_neighborhood hi
  exact (normal_model N ⟨x,hx⟩).cofinal

end ANNS.ChapterIII.Triangulations
