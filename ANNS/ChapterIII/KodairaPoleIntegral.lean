module

public import ANNS.ChapterIII.KodairaPolePsh

/-! # ANNS III.2.136. Local integrability of the cut-off pole in arbitrary bundle charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

namespace PolePatch

variable (P : PolePatch A n) {α : ℝ} {p y : X} {t : ℂ}


variable (Q : PolePatch A (n+1))

theorem weight_integrable (hp : p ∈ Q.K) (α : ℝ)
    (M : HolBundle.Object A 1) (d : M.data.Display) :
    LocallyIntegrableOn (Q.weight α p 0 ∘ d.e.symm) d.domain volume := by
  intro z hz
  have ht := d.e.map_target hz.1
  by_cases he : d.e.symm z = p
  · have hc := (closure_coords (a := d.chart) ht).mpr
      (Q.finite_dense p (he.symm ▸ Q.center_in hp))
    rw [show d.chart.e (d.chart.e.symm z) = z from d.e.right_inv hz.1] at hc
    obtain ⟨V,hv,ho,_,hi⟩ :=
      (psh_coords d.admitted (Q.singular_psh p)).local_ball volume
        (open_coords _ Q.d.open_source) (z := z) ⟨hz.1,show d.e.symm z ∈ Q.d.source from he.symm ▸ Q.center_in hp⟩ hc
    have ha : d.e.symm ⁻¹' Q.W ∈ 𝓝 z :=
      (d.e.symm.continuousAt hz.1).preimage_mem_nhds
        (Q.opened.mem_nhds (he.symm ▸ Q.within hp))
    obtain ⟨W,hs,hw,hm⟩ := _root_.mem_nhds_iff.mp (inter_mem hv ha)
    refine ⟨W,mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hm),?_⟩
    refine ((hi.mono_set (hs.trans inter_subset_left)).const_mul α).congr ?_
    filter_upwards [ae_restrict_mem hw.measurableSet] with w h
    change α * Plurisubharmonic.realValue (Q.singular p) (d.e.symm w) =
      Q.weight α p 0 (d.e.symm w)
    rw [weight,Q.plateau _ (hs h).2,one_pow,one_mul,singular_real]
  have hs := (realC_iff d.admitted ht).mp (Q.regular hp (Or.inr he) α (t := 0))
  change ContDiffAt ℝ ∞ (Q.weight α p 0 ∘ d.e.symm) (d.e (d.e.symm z)) at hs
  rw [d.e.right_inv hz.1] at hs
  obtain ⟨V,ho,hm,hh⟩ := Strict.c2_near (hs.of_le (by simp))
  have hi := hh.continuousOn.locallyIntegrableOn (μ := volume) ho.measurableSet z hm
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hm)] at hi
  obtain ⟨W,hw,hw'⟩ := hi
  exact ⟨W,mem_nhdsWithin_of_mem_nhds hw,hw'⟩
end PolePatch

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
