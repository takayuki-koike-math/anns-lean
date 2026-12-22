module

public import ANNS.ChapterIII.UniformDirSmooth

/-! # ANNS III.2.176. Composing local smooth functions in scalar charts. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : X → ℝ} {h : ℝ → ℝ} {l : X → E}


variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem C.at_symm (hl : D.C l ((D.c i).symm z)) (hz : z ∈ (D.c i).target) :
    ContDiffAt ℝ ∞ (l ∘ (D.c i).symm) z := by
  have h := hl.read ((D.c i).map_target hz)
  rwa [(D.c i).right_inv hz] at h

theorem C.comp {g : E → E'} (hl : D.C l x) (hg : ContDiffAt ℝ ∞ g (l x)) :
    D.C (g ∘ l) x := by
  unfold C at *
  apply ContDiffAt.comp _ _ hl
  rwa [Function.comp_apply,(D.c x).left_inv (D.center x)]

theorem C.pull {g : ℂ → E} (hi : x ∈ (D.c i).source)
    (hg : ContDiffAt ℝ ∞ g (D.c i x)) : D.C (g ∘ D.c i) x :=
  (D.analytic (TranslationCurve.chart_good hi)).comp hg

theorem C.re (hl : D.C F x) : D.C (fun y => (F y).re) x :=
  hl.comp (g:=Complex.reCLM) Complex.reCLM.contDiff.contDiffAt

theorem C.im (hl : D.C F x) : D.C (fun y => (F y).im) x :=
  hl.comp (g:=Complex.imCLM) Complex.imCLM.contDiff.contDiffAt

theorem C.add {m : X → E} (hl : D.C l x) (hm : D.C m x) : D.C (l + m) x :=
  (hl.read (D.center x)).add (hm.read (D.center x))

theorem C.sub {m : X → E} (hl : D.C l x) (hm : D.C m x) : D.C (l - m) x :=
  (hl.read (D.center x)).sub (hm.read (D.center x))

theorem C.mul (hu : D.C u x) (hv : D.C v x) : D.C (u * v) x :=
  (hu.read (D.center x)).mul (hv.read (D.center x))

theorem C.smul (hu : D.C u x) (hl : D.C l x) : D.C (u • l) x :=
  (hu.read (D.center x)).smul (hl.read (D.center x))

theorem C.const_smul (r : ℝ) (hl : D.C l x) : D.C (r • l) x :=
  (C.const D r).smul hl

theorem C.zero_of_out (ho : x ∉ tsupport l) (D : Surface A) : D.C l x :=
  (C.const D 0).congr (notMem_tsupport_iff_eventuallyEq.mp ho).symm

end Surface

end ANNS.ChapterIII.Uniformization
