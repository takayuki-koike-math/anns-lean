module

public import ANNS.ChapterIII.UniformDirWedge

/-! # ANNS III.2.176. Scalar chart identities for supported integrands. -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chart_integral {f : X → E} {g : ℂ → E}
    (hm : AEStronglyMeasurable f D.μ)
    (hf : ∀ x, x ∉ (D.c i).source → f x = 0)
    (hg : ∀ z, z ∉ (D.c i).target → g z = 0)
    (he : ∀ z ∈ (D.c i).target, D.ρ i z • f ((D.c i).symm z) = g z) :
    (Integrable f D.μ ↔ Integrable g) ∧
    (∫ x, f x ∂D.μ) = ∫ z, g z := by
  have hi := integrable_symm (D:=D) (D.c i).open_target.measurableSet (Subset.refl _) hm.restrict
  have hj := integral_symm (D:=D) (D.c i).open_target.measurableSet (Subset.refl _) hm.restrict
  have hv : (D.c i).symm '' (D.c i).target = (D.c i).source :=
    (D.c i).symm.image_source_eq_target
  have ha : support f ⊆ (D.c i).source := fun x h => Classical.byContradiction fun hn => h (hf x hn)
  have hb : support g ⊆ (D.c i).target := fun z h => Classical.byContradiction fun hn => h (hg z hn)
  rw [hv,integrableOn_iff_integrable_of_support_subset ha] at hi
  rw [hv,setIntegral_eq_integral_of_forall_compl_eq_zero hf] at hj
  refine ⟨hi.trans (Iff.trans ?_ (integrableOn_iff_integrable_of_support_subset hb)),
    hj.trans (Eq.trans (setIntegral_congr_fun (D.c i).open_target.measurableSet
      (fun z hz => he z hz)) (setIntegral_eq_integral_of_forall_compl_eq_zero hg))⟩
  exact integrableOn_congr_fun (fun z hz => he z hz) (D.c i).open_target.measurableSet

theorem chart_curl (hv : D.Test v) (hu : ∀ x ∈ tsupport v,D.C u x)
    (he : tsupport v ⊆ (D.c i).source) :
    Integrable (D.wedge u v) D.μ ∧ ∫ x,D.wedge u v x ∂D.μ = 0 := by
  have hs := support_move (e:=D.c i) hv.compact he
  have h := Planar.curl (u:=u ∘ (D.c i).symm) (v:=move (D.c i) v) (by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hs hz
    apply (hu y hy).read (he hy)) (hv.move_smooth he) (compact_move hv.compact he)
  have ht := chart_integral (D:=D) (i:=i) (wedge_meas hv hu).aestronglyMeasurable
    (fun _ hn => D.wedge_out u (fun hw => hn (he hw))) (g:=fun z =>
    (Planar.grad (u ∘ (D.c i).symm) z * conj (Planar.grad (move (D.c i) v) z)).im)
    (by
      intro z hz
      have hn : z ∉ tsupport (move (D.c i) v) :=
        fun h => hz (((D.c i).mapsTo.mono_left he).image_subset (hs h))
      have hz' : move (D.c i) v =ᶠ[𝓝 z] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp hn
      simp [Planar.grad_congr hz',Planar.grad_const])
    (fun _ hz => wedge_pull hv hu hz)
  exact ⟨ht.1.mpr h.1,ht.2.trans h.2⟩

end Surface

end ANNS.ChapterIII.Uniformization
