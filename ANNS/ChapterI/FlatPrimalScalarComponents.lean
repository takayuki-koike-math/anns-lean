module

public import ANNS.ChapterI.FlatPrimalGaugeDifferential
public import ANNS.ChapterI.ScalarVectorForms
public import ANNS.ChapterI.ScalarChartRegularity
public import ANNS.ChapterI.ManifoldFormOperators
public import ANNS.ChapterI.ManifoldDeRhamComplex

/-! # Original scalar components of native forms in the constructed flat frame

The coefficient frame is the proved simply-connected flat trivialization.
The original native and scalar adapted chart covers may differ.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p : ℕ}

local instance flatScalarComponentsTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance flatScalarComponentsTangentSpace (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

def flatScalarSection (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (i : Fin r) : ManifoldExteriorDerivative.Section (E := E) (M := M) p :=
  fun x ↦ ScalarVectorForms.component _ r p i (c.flatPrimalForm hc η x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem flatScalar_coordinate (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (i : Fin r) (a : OpenPartialHomeomorph M E) (y : E) :
    ManifoldExteriorDerivative.coordinate a (c.flatScalarSection hc η i) y=
      ScalarVectorForms.component E r p i (c.flatPrimalCoordinate hc a η y) := by
  ext v
  rfl

theorem flatScalar_coordinate_smooth (η : Primal.Forms A p) (i : Fin r) (j : A.Index) :
    ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) (c.flatScalarSection hc η.val i))
      (A.chart j).target :=
  (((ScalarVectorForms.component E r p i).restrictScalars ℝ).contDiff.comp_contDiffOn
    (c.flatPrimalCoordinate_local_smooth hc A η j)).congr (fun y _ ↦ c.flatScalar_coordinate hc η.val i (A.chart j) y)

def toScalarComponents (η : Primal.Forms A p) (i : Fin r) : ManifoldDeRham.Space D p :=
  ManifoldExteriorDerivative.ofScalarSection D (c.flatScalarSection hc η.val i)
    (fun j ↦ ManifoldExteriorDerivative.coordinate_smooth_of_cover A.chart A.modelCover.chart_smooth
      A.modelCover.covers _ (c.flatScalar_coordinate_smooth hc A η i) (D.chart j) (D.modelCover.chart_smooth j))

theorem scalarForm_toScalarComponents (η : Primal.Forms A p) (i : Fin r) :
    ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D η i)=c.flatScalarSection hc η.val i :=
  ManifoldExteriorDerivative.scalarForm_ofScalarSection D _ _

theorem toScalarComponents_apply (η : Primal.Forms A p) (i : Fin r) (x : M)
    (v : Fin p → TangentSpace 𝓘(ℝ,E) x) :
    ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D η i) x v=
      c.nativeFlatEquiv hc x (η.val x v) i := by
  rw [scalarForm_toScalarComponents]
  rfl

def fromScalarComponentsSection (η : Fin r → ManifoldDeRham.Space D p) :
    Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p :=
  c.nativePrimalForm hc (fun x ↦ (ScalarVectorForms.componentEquiv _ r p).symm
    (fun i ↦ ManifoldSimplexCurrents.scalarForm D (η i) x))

theorem fromScalarComponents_coordinate (η : Fin r → ManifoldDeRham.Space D p)
    (j : A.Index) {y : E} (hy : y ∈ (A.chart j).target) :
    Primal.coordinate A (c.fromScalarComponentsSection hc D η) j y=
      ConnectionForms.coefficientAction E (Fin r → ℂ) p
        (actionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)⁻¹).toContinuousLinearMap
        ((ScalarVectorForms.componentEquiv E r p).symm
          (fun i ↦ ManifoldExteriorDerivative.coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm D (η i)) y)) := by
  rw [c.primalCoordinate_eq_flatPrimalCoordinate hc A _ j hy]
  congr 1
  unfold flatPrimalCoordinate fromScalarComponentsSection
  rw [flatPrimalForm_nativePrimalForm]
  ext v i
  rfl

theorem fromScalarComponents_smooth (η : Fin r → ManifoldDeRham.Space D p) (j : A.Index) :
    ContDiffOn ℝ ∞ (Primal.coordinate A (c.fromScalarComponentsSection hc D η) j) (A.chart j).target := by
  have hs : ContDiffOn ℝ ∞ (fun y ↦ (ScalarVectorForms.componentEquiv E r p).symm
      (fun i ↦ ManifoldExteriorDerivative.coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm D (η i)) y))
      (A.chart j).target :=
    (((ScalarVectorForms.componentEquiv E r p).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr (fun i ↦ ChartScalarReconstruction.coordinate_smooth (A.chart j) (A.modelCover.chart_smooth j) D (η i))))
  intro y hy
  let L := (ConnectionForms.coefficientAction E (Fin r → ℂ) p
    (actionCLE (F := Fin r → ℂ) (c.flatGaugeChart hc A j y)⁻¹).toContinuousLinearMap).restrictScalars ℝ
  have he : Primal.coordinate A (c.fromScalarComponentsSection hc D η) j =ᶠ[𝓝 y]
      (fun z ↦ L ((ScalarVectorForms.componentEquiv E r p).symm
        (fun i ↦ ManifoldExteriorDerivative.coordinate (A.chart j) (ManifoldSimplexCurrents.scalarForm D (η i)) z))) := by
    filter_upwards [(A.chart j).open_target.mem_nhds hy,c.flatGaugeChart_eventually hc A j hy] with z hz hg
    rw [c.fromScalarComponents_coordinate hc A D η j hz,hg]
    rfl
  exact ((L.contDiff.contDiffAt.comp y (hs.contDiffAt ((A.chart j).open_target.mem_nhds hy))).congr_of_eventuallyEq he).contDiffWithinAt

def fromScalarComponents (η : Fin r → ManifoldDeRham.Space D p) : Primal.Forms A p :=
  ⟨c.fromScalarComponentsSection hc D η,c.fromScalarComponents_smooth hc A D η⟩

end ANNS.CousinData.Cocycle
