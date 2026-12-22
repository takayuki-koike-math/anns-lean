module

public import ANNS.ChapterIII.KodairaPullMetric
public import ANNS.ChapterIII.CurvatureKahlerMetric
public import ANNS.ChapterIII.FubiniStudyMetric
public import ANNS.ChapterIII.RealAnyOverlap
public import ANNS.ChapterIII.PullDolbeault

/-! # ANNS v1.2, p. 511. Pullback of the Fubini–Study form

The curvature calculation is an equality of differential forms on the source.
It uses local weights and formula (125) before passing to any cohomology group.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Set
open HolBundle HolBundle.Presentation KodairaEmbedding
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Topology Classical TensorProduct LinearAlgebra.Projectivization

namespace KodairaEmbedding.MetricTransfer

variable {X Y : TopCat.{0}} {A : Atlas X} {B : Atlas Y} {F : X ⟶ Y}
    {M : HolBundle.Object B 1} {L : HolBundle.Object A 1}
    (g : A.Immersion B F) (u : (M.data.pullObject g.regular).data.Iso L.data) (k : M.data.Metric)

/-- The frame chosen for the pullback over the chart centered at x. -/
abbrev pd (b : M.data.Display) (x : X) : L.data.Display :=
  pulled (M := M) (L := L) g u (b,x)

theorem pd_maps (b : M.data.Display) (x : X) :
    MapsTo F (pd g u b x).base b.base := fun _ h ↦ h.2

theorem pull_phi (b : M.data.Display) (x : X) :
    (Display.along_substitution (F := F) g.regular (pd g u b x) b
      (pd_maps g u b x)).scalarMap (k.φ b) = (metric g u k).φ (pd g u b x) := by
  let a := pd g u b x
  let h := Display.along_substitution (F := F) g.regular a b (pd_maps g u b x)
  apply scalar_ext
  intro z hz
  have ha : a.e.symm z ∈ a.base := a.from_domain hz
  have hb := pd_maps g u b x ha
  rw [h.scalarMap_apply _ hz,k.phi_apply b ⟨_,h.map hz⟩,(metric g u k).phi_apply a ⟨z,hz⟩]
  change (k.weight b (b.e.symm (b.e (F (a.e.symm z)))) : ℂ) =
    ((metric g u k).weight a (a.e.symm z) : ℂ)
  rw [b.e.left_inv (b.source hb)]
  exact congrArg Complex.ofReal (weight g u k (b,x) ha).symm

theorem pull_curvature (b : M.data.Display) (x : X) :
    (Display.along_substitution (F := F) g.regular (pd g u b x) b
      (pd_maps g u b x)).pullForm (k.lineTheta b) =
      (metric g u k).lineTheta (pd g u b x) := by
  let a := pd g u b x
  let h := Display.along_substitution (F := F) g.regular a b (pd_maps g u b x)
  rw [k.lineTheta_partial,(metric g u k).lineTheta_partial,
    h.formula_125,h.formula_125]
  have ht : h.pullForm (k.localWeight b) = (metric g u k).localWeight a := by
    change h.pullForm (k.φ b ⊗ₜ[ℂ] 1) = (metric g u k).φ a ⊗ₜ[ℂ] 1
    rw [h.pullForm_scalar,pull_phi g u k]
  rw [ht]

/-- Curvature commutes with the given pullback as actual normalized real forms. -/
theorem pull_chern :
    M.data.pullReal (F := F) L.data g.regular ⊤ 2 (k.chernReal ⊤) =
      (metric g u k).chernReal ⊤ := by
  apply real_ext
  intro a x ha hx
  obtain ⟨b,hb⟩ := M.data.displays_cover (F x)
  let c := pd g u b x
  have hc : x ∈ c.base := ⟨A.mem x,hb⟩
  rw [realAt_overlap _ a c ha hc hx,realAt_overlap ((metric g u k).chernReal ⊤) a c ha hc hx]
  congr 1
  rw [real_read _ c le_top hc,real_read _ c le_top hc,
    M.data.pullReal_coord L.data (F := F) g.regular _ ⟨c,le_top⟩ ⟨b,le_top⟩ (pd_maps g u b x)]
  let t := Display.along_substitution (F := F) g.regular c b (pd_maps g u b x)
  change evaluate c.domain (c.e x) (t.pullForm (chernScale • k.lineTheta b)) =
    evaluate c.domain (c.e x) (chernScale • (metric g u k).lineTheta c)
  rw [map_smul,pull_curvature g u k]

end KodairaEmbedding.MetricTransfer

namespace ProjectiveMetric.Induced

open ProjectiveAtlas QuotientLine
open HolBundle.Presentation.Hodge

variable {X : TopCat.{0}} {A : Atlas X} {n m : ℕ}
    {F : X ⟶ TopCat.of (Space n)} (g : A.Immersion (standard n) F)

/-- The restriction of the hyperplane line bundle to the immersed manifold. -/
abbrev line : HolBundle.Object A 1 := (dualLine n).data.pullObject g.regular

def identityDisplay : (line g).data.Iso (line g).data :=
  ⟨fun _ ↦ LinearEquiv.refl ℂ _, Atlas.identity _⟩

def metric : (line g).data.Metric :=
  MetricTransfer.metric (M := dualLine n) (L := line g) g (identityDisplay g)
    (QuotientLine.metric n)

theorem positive : (metric g).IsPositive :=
  MetricTransfer.positive (M := dualLine n) (L := line g) g (identityDisplay g)
    (QuotientLine.metric n) (QuotientLine.isPositive n)

/-- Pullback of the normalized Fubini–Study representative. -/
def form : (line g).data.RealForms ⊤ 2 :=
  (dualLine n).data.pullReal (line g).data (F := F) g.regular ⊤ 2
    ((QuotientLine.metric n).chernReal ⊤)

theorem form_eq : form g = (metric g).chernReal ⊤ :=
  MetricTransfer.pull_chern (F := F) (M := dualLine n) (L := line g) g (identityDisplay g)
    (QuotientLine.metric n)

theorem closed : (line g).data.realD ⊤ 2 (form g) = 0 := by
  rw [form_eq]
  exact ((metric g).chernCocycle ⊤).property

/-- In the convention of ANNS the curvature has the factor 2π
relative to the normalized real first Chern form. -/
theorem read (a : (line g).data.Display) {x : X} (hx : x ∈ a.base) :
    (2 * (Real.pi : ℂ)) • realAt (form g) a x = (metric g).iCurvature a x := by
  rw [form_eq]
  exact ((metric g).iCurvature_eq a hx).symm

theorem positive_at (a : (line g).data.Display) {x : X} (hx : x ∈ a.base) :
    Fundamental.Positive ((2 * (Real.pi : ℂ)) • realAt (form g) a x) := by
  rw [read g a hx]
  exact positive g a x hx

def kahlerMetric (b : A.Pure m) : Fundamental.Metric b :=
  curvatureMetric (metric g) (positive g) b

theorem kahler (b : A.Pure m) : (kahlerMetric g b).Kahler :=
  curvatureMetric_kahler (metric g) (positive g) b


open OneOne
open scoped ComplexOrder Matrix

private theorem scale_pp (a : OneOne.Mat m) (s : ℝ) :
    ppForm singleRow (s • a) = s • ppForm singleRow a := by
  simp only [ppForm, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem scale_pos {v : Alg m} (hv : Fundamental.Positive v) {s : ℝ} (hs : 0 < s) :
    Fundamental.Positive (s • v) := by
  rw [← hv.recover,← scale_pp]
  exact (Fundamental.positive_iff _).mpr (hv.read_pos.smul hs)

private theorem scale_eq (a : (line g).data.Display) {x : X} (hx : x ∈ a.base) :
    (2 * Real.pi)⁻¹ • (metric g).iCurvature a x = realAt (form g) a x := by
  have ht : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [← read g a hx,ht,Complex.coe_smul,inv_smul_smul₀ (by positivity)]

/-- Positivity of the normalized pullback in every coordinate display. -/
theorem form_positive (a : (line g).data.Display) {x : X} (hx : x ∈ a.base) :
    Fundamental.Positive (realAt (form g) a x) := by
  rw [← scale_eq g a hx]
  exact scale_pos (positive g a x hx) (by positivity)

theorem scale_chart (b : A.Pure m) (a : X → OneOne.Mat m)
    (c : OpenPartialHomeomorph X (H m)) (s : ℝ) :
    b.matrixIn (fun x ↦ s • a x) c = s • b.matrixIn a c := by
  funext z
  simp only [Atlas.Pure.matrixIn,OneOne.pull,Matrix.transpose_smul,Matrix.mul_smul,
    Matrix.smul_mul,Pi.smul_apply]

/-- The metric with the normalization of III.2.128. -/
def normalized (b : A.Pure m) : Fundamental.Metric b := by
  let h := kahlerMetric g b
  refine ⟨fun x ↦ (2 * Real.pi)⁻¹ • h.val x,
    fun x ↦ (h.property.1 x).smul (by positivity),?_⟩
  intro c hc z hz
  rw [scale_chart]
  exact fun i j ↦ (h.property.2 c hc z hz i j).const_smul ((2 * Real.pi)⁻¹ : ℝ)

private theorem scaled_form (s : ℝ) (a : H m → OneOne.Mat m) :
    NormalCoordinates.form (s • a) = s • NormalCoordinates.form a := by
  funext z
  simp only [NormalCoordinates.form,Pi.smul_apply,Matrix.smul_apply,
    mul_smul_comm,Finset.smul_sum,smul_assoc]

theorem normalized_kahler (b : A.Pure m) : (normalized g b).Kahler := by
  intro x
  apply ((normalized g b).at_point_iff x).mpr
  let h := kahlerMetric g b
  have hc := (h.at_point_iff x).mp (kahler g b x)
  change extDeriv (NormalCoordinates.form
    (b.matrixIn (fun y ↦ (2 * Real.pi)⁻¹ • h.val y) (b.coord x))) (b.coord x x) = 0
  rw [scale_chart,scaled_form,extDeriv_smul,hc,smul_zero]

/-- The normalized fundamental form is the very same pullback at every point. -/
theorem normalized_form (b : A.Pure m) (x : X) :
    (normalized g b).form.val x =
      realAt (form g) (HolBundle.Presentation.Metric.center (line g).data b x).val x := by
  let P := (line g).data
  let a := (HolBundle.Presentation.Metric.center P b x).val
  have hx : x ∈ a.base := HolBundle.Presentation.Metric.center_mem P b x
  change ppForm singleRow ((2 * Real.pi)⁻¹ • curvatureMatrix (metric g) a (atCenter P b x)) = _
  rw [scale_pp,curvature_pp]
  exact scale_eq g a hx

end ProjectiveMetric.Induced

end ANNS.ChapterIII.ComplexGeometry
