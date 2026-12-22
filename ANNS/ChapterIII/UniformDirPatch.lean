module

public import ANNS.ChapterIII.UniformDirOff
public import ANNS.ChapterIII.PluriharmonicUniqueness

/-! # ANNS III.2.176. Local smooth corrections with prescribed real differential. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

namespace Source

variable {H : X → ℂ} (L : D.Source p H)


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

/-- A local correction to the trial pole. At the pole the correction is holomorphic,
and the singular part is already the standard principal part. -/
structure Patch (D : Surface A) (p : X) (H : X → ℂ) (Y : D.Hilbert) (S : Set X)
    (k : X → ℂ) : Prop where
  smooth : ∀ x ∈ S,D.C k x
  regular : ∀ x ∈ S,x ≠ p → A.Good (H+k) x
  atPole : p ∈ S → A.Good k p
  agrees : D.grad (fun x => (k x).re) =ᵐ[D.μ.restrict S] ⇑Y

variable [T2Space X] {Y : D.Hilbert}

include L in
theorem correct_at_pole (h : Correct D p H Y) :
    ∃ T ∈ 𝓝 p,IsOpen T ∧ ∃ k,Patch D p H Y T k := by
  obtain ⟨S,he,hSo,hp⟩ := _root_.mem_nhds_iff.mp (L.defect_zero.and L.near_good)
  have hs := h.near (S:=S) (fun _ hx => (he hx).1)
  have hn : S ∈ 𝓝 p := hSo.mem_nhds hp
  obtain ⟨T,ht,ho,hi,k,hk,hg⟩ :=
    primitive_near hn (Lp.stronglyMeasurable Y).measurable hs ((Lp.memLp Y).restrict S)
  exact ⟨T,ht,ho,k,fun y hy => D.analytic (hk y hy),
    fun y hy hn => ((he (hi hy)).2 hn).add (hk y hy),hk p,hg⟩

include L in
theorem correct_off (h : Correct D p H Y) (hx : x ≠ p) :
    ∃ T ∈ 𝓝 x,IsOpen T ∧ ∃ k,Patch D p H Y T k := by
  obtain ⟨S,T,hS,hT,hxS,hpT,hST⟩ := t2_separation hx
  have hh : Tᶜ ∈ 𝓝 x := mem_of_superset (hS.mem_nhds hxS) hST.subset_compl_right
  have hp : p ∉ Tᶜ := fun hn => hn hpT
  have hu (x : X) (he : x ≠ p) := (L.smooth x he).re
  have hm := (measurable_grad_off hu).add (Lp.stronglyMeasurable Y).measurable
  have hi := (mem_off L.compact_re hu hT.isClosed_compl hp).add ((Lp.memLp Y).restrict Tᶜ)
  obtain ⟨V,hv,ho,hs,k,hk,hg⟩ := primitive_near hh hm (Correct.off L h hp) hi
  have hn (y : X) (hy : y ∈ V) : y ≠ p := fun e => hp (e ▸ hs hy)
  refine ⟨V,hv,ho,k-H,fun y hy => (D.analytic (hk y hy)).sub (L.smooth y (hn y hy)),
    fun y hy _ => ?_,fun h => (hn p h rfl).elim,?_⟩
  · rw [add_sub_cancel]
    exact hk y hy
  have he : (fun z => ((k-H) z).re) = (fun z => (k z).re) - fun z => (H z).re := rfl
  rw [he]
  filter_upwards [ae_restrict_mem ho.measurableSet,hg] with y hy h
  rw [grad_sub (D.analytic (hk y hy)).re (hu _ (hn _ hy)),h,Pi.add_apply,add_sub_cancel_left]

include L in
theorem local_correction (h : Correct D p H Y) (x : X) :
    ∃ T ∈ 𝓝 x,IsOpen T ∧ ∃ k,Patch D p H Y T k := by
  by_cases hx : x = p
  · subst x
    exact L.correct_at_pole h
  exact L.correct_off h hx

end Source

end Surface

end ANNS.ChapterIII.Uniformization
