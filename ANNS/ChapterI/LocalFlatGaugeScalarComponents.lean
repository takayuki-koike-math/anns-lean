module

public import ANNS.ChapterI.LocalFlatGaugeCoordinates
public import ANNS.ChapterI.NativeIdentityOpenScalar
public import ANNS.ChapterI.NativeIdentityCanonicalAtlas
public import ANNS.ChapterI.ScalarVectorForms

/-! # Scalar components of actual native forms on a locally trivialized open subset

The parallel frame is only needed on the specified open subset. The ambient
manifold and flat bundle may have arbitrary topology. Both atlases are the
original adapted atlases; no compatibility of the two covers is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle.LocalFlatGauge
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] {c : Cocycle ι M G} {U : Opens M}
    (g : LocalFlatGauge c U) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))


variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ)
    (((NativeIdentityCanonical.cocycle M 1)).NativeFiber (F := Fin 1 → ℂ) (NativeIdentityCanonical.flat M 1))) {p : ℕ}

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

def flatScalarSection (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (i : Fin r) : ManifoldExteriorDerivative.Section (E := E) (M := M) p :=
  fun x ↦ ScalarVectorForms.component _ r p i (g.flatPrimalForm hc η x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem flatScalar_coordinate (η : Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (i : Fin r) (a : OpenPartialHomeomorph M E) (y : E) :
    ManifoldExteriorDerivative.coordinate a (g.flatScalarSection hc η i) y=
      ScalarVectorForms.component E r p i (g.flatPrimalCoordinate hc a η y) := by
  ext v
  rfl

theorem flatScalar_coordinate_smoothOn (η : Primal.Open.Space A U p) (i : Fin r) (j : A.Index) :
    ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) (g.flatScalarSection hc η.val i))
      (Primal.Open.domain A U j) :=
  (((ScalarVectorForms.component E r p i).restrictScalars ℝ).contDiff.comp_contDiffOn
    (g.flatPrimalCoordinate_smoothOn hc A η j)).congr (fun y _ ↦ g.flatScalar_coordinate hc η.val i (A.chart j) y)

theorem flatPrimalCoordinate_smoothOn_any (a : OpenPartialHomeomorph M E)
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (η : Primal.Open.Space A U p) :
    ContDiffOn ℝ ∞ (g.flatPrimalCoordinate hc a η.val)
      (ManifoldExteriorDerivative.openCoordinateDomain U a) := by
  have hs : ContDiffOn ℝ ∞ (fun y ↦ (ScalarVectorForms.componentEquiv E r p).symm
      (fun i ↦ ManifoldExteriorDerivative.coordinate a (g.flatScalarSection hc η.val i) y))
      (ManifoldExteriorDerivative.openCoordinateDomain U a) :=
    ((ScalarVectorForms.componentEquiv E r p).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr (fun i ↦ ManifoldExteriorDerivative.coordinate_smoothOn_of_cover A.chart
        A.modelCover.chart_smooth A.modelCover.covers U _ (g.flatScalar_coordinate_smoothOn hc A η i) a ha))
  exact hs.congr (fun _ _ ↦ by ext v i; rfl)

def toScalarComponents (η : Primal.Open.Space A U p) (i : Fin r) : Primal.Open.Space D U p :=
  NativeIdentityFlat.fromScalarOpenSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D (NativeIdentityCanonical.transitions M 1) U (g.flatScalarSection hc η.val i)
    (fun j ↦ ManifoldExteriorDerivative.coordinate_smoothOn_of_cover A.chart A.modelCover.chart_smooth
      A.modelCover.covers U _ (g.flatScalar_coordinate_smoothOn hc A η i)
        (D.chart j) (D.modelCover.chart_smooth j)) (by
      intro x hx
      apply ContinuousAlternatingMap.ext
      intro v
      change (g.nativeEquiv hc x) (η.val x v) i=0
      rw [η.property.2 x hx]
      simp)

theorem scalarSection_toScalarComponents (η : Primal.Open.Space A U p) (i : Fin r) :
    NativeIdentityFlat.toScalarSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) (g.toScalarComponents hc A D η i).val=
      g.flatScalarSection hc η.val i :=
  NativeIdentityFlat.toScalar_fromScalarOpenSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D (NativeIdentityCanonical.transitions M 1) U _ _ _

def fromScalarComponentsSection (η : Fin r → Primal.Open.Space D U p) :
    Primal.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p :=
  g.nativePrimalForm hc (fun x ↦ (ScalarVectorForms.componentEquiv _ r p).symm
    (fun i ↦ NativeIdentityFlat.toScalarSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) (η i).val x))

theorem fromScalarComponents_coordinate (η : Fin r → Primal.Open.Space D U p)
    (j : A.Index) {y : E} (hy : y ∈ Primal.Open.domain A U j) :
    Primal.coordinate A (g.fromScalarComponentsSection hc D η) j y=
      ConnectionForms.coefficientAction E (Fin r → ℂ) p
        (actionCLE (F := Fin r → ℂ) (g.chartGauge hc A j y)⁻¹).toContinuousLinearMap
        ((ScalarVectorForms.componentEquiv E r p).symm
          (fun i ↦ ManifoldExteriorDerivative.coordinate (A.chart j)
            (NativeIdentityFlat.toScalarSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) (η i).val) y)) := by
  rw [g.primalCoordinate_eq_flatPrimalCoordinate hc A _ j hy]
  congr 1
  unfold flatPrimalCoordinate fromScalarComponentsSection
  rw [flatPrimalForm_nativePrimalForm]
  ext v i
  rfl

theorem fromScalarComponents_smoothOn (η : Fin r → Primal.Open.Space D U p) (j : A.Index) :
    ContDiffOn ℝ ∞ (Primal.coordinate A (g.fromScalarComponentsSection hc D η) j)
      (Primal.Open.domain A U j) := by
  have hs : ContDiffOn ℝ ∞ (fun y ↦ (ScalarVectorForms.componentEquiv E r p).symm
      (fun i ↦ ManifoldExteriorDerivative.coordinate (A.chart j)
        (NativeIdentityFlat.toScalarSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) (η i).val) y)) (Primal.Open.domain A U j) :=
    (((ScalarVectorForms.componentEquiv E r p).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr (fun i ↦ NativeIdentityFlat.scalar_coordinate_smoothOn_any (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D (NativeIdentityCanonical.transitions M 1) U
        (η i) (A.chart j) (A.modelCover.chart_smooth j))))
  intro y hy
  let L := (ConnectionForms.coefficientAction E (Fin r → ℂ) p
    (actionCLE (F := Fin r → ℂ) (g.chartGauge hc A j y)⁻¹).toContinuousLinearMap).restrictScalars ℝ
  have he : Primal.coordinate A (g.fromScalarComponentsSection hc D η) j =ᶠ[𝓝 y]
      (fun z ↦ L ((ScalarVectorForms.componentEquiv E r p).symm
        (fun i ↦ ManifoldExteriorDerivative.coordinate (A.chart j)
          (NativeIdentityFlat.toScalarSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) (η i).val) z))) := by
    filter_upwards [(Primal.Open.domain A U j).isOpen.mem_nhds hy,g.chartGauge_eventually hc A j hy] with z hz hg
    rw [g.fromScalarComponents_coordinate hc A D η j hz,hg]
    rfl
  exact ((L.contDiff.contDiffAt.comp y (hs.contDiffAt ((Primal.Open.domain A U j).isOpen.mem_nhds hy))).congr_of_eventuallyEq he).contDiffWithinAt

def fromScalarComponents (η : Fin r → Primal.Open.Space D U p) : Primal.Open.Space A U p :=
  ⟨g.fromScalarComponentsSection hc D η,⟨g.fromScalarComponents_smoothOn hc A D η,by
    intro x hx
    apply ContinuousAlternatingMap.ext
    intro v
    change (g.nativeEquiv hc x).symm (fun i ↦ (η i).val x v 0)=0
    have he : (fun i ↦ (η i).val x v 0)=0 := by
      funext i
      rw [(η i).property.2 x hx]
      rfl
    rw [he,map_zero]⟩⟩

end ANNS.CousinData.Cocycle.LocalFlatGauge
