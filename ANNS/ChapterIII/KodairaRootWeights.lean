module

public import ANNS.ChapterIII.KodairaFormDisplays
public import ANNS.ChapterIII.LineHessian
public import ANNS.ChapterIII.StrictMatrix
public import ANNS.ChapterIII.SmoothOnWindow

/-! # ANNS v1.2 pp.483–484. The Hessian of the m-th root metric in any display -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open Plurisubharmonic.PotentialCurrent

theorem curvature_matrix (h : L.data.Metric) (a : L.data.Display) (ha : x ∈ a.base)
    (f : H a.dim → ℝ) (hf : ∀ᶠ w in 𝓝 (a.e x), h.weight a (a.e.symm w) = f w) :
    h.iCurvature a x = ppForm OneOne.singleRow (Strict.matrix f (a.e x)) :=
  h.curvature_of_weight a (a.to_domain ha) f hf

theorem pp_smul (s : ℝ) (M : OneOne.Mat n) :
    ppForm OneOne.singleRow (s • M) = s • ppForm OneOne.singleRow M := by
  simp only [ppForm,Matrix.smul_apply,Finset.smul_sum,smul_assoc]

variable [T2Space X] [ParacompactSpace X]

theorem root_curvature (h : L.data.Metric) (k : (Line.power L m).data.Metric) (hm : 0 < m)
    (a : L.data.Display) (ha : x ∈ a.base) :
    ∃ b : (Line.power L m).data.Display, x ∈ b.base ∧
      (rootMetric L h k).iCurvature a x =
        (m:ℝ)⁻¹ • k.iCurvature (aligned a b) x := by
  obtain ⟨b,hb,he⟩ := root_weight L h k hm a ha
  refine ⟨b,hb,?_⟩
  let d := aligned a b
  have hd : x ∈ d.base := aligned_mem a b ha hb
  let f := k.weight d ∘ d.e.symm
  have hs : ContDiffAt ℝ 2 f (d.e x) :=
    ((k.smooth_weight d).contDiffAt (d.domain.isOpen.mem_nhds (d.to_domain hd))).of_le (by simp)
  have hw : ∀ᶠ w in 𝓝 (a.e x), (rootMetric L h k).weight a (a.e.symm w) =
      ((m:ℝ)⁻¹ • f) w := by
    filter_upwards [(a.e.tendsto_symm (a.source ha)).eventually he] with w hw
    exact hw
  refine (curvature_matrix L _ a ha _ hw).trans ?_
  have hk := curvature_matrix (Line.power L m) k d hd f (Eventually.of_forall fun _ ↦ rfl)
  change ppForm OneOne.singleRow (Strict.matrix ((m:ℝ)⁻¹ • f) (d.e x)) =
    (m:ℝ)⁻¹ • k.iCurvature d x
  rw [hk,matrix_smul hs,pp_smul]

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
