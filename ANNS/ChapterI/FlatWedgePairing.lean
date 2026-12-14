module

public import ANNS.ChapterI.FlatRegularCurrents
public import ANNS.ChapterI.FlatSectionPairing
public import ANNS.ChapterI.BundleExteriorProduct

/-! # The intrinsic scalar wedge of a primal form and a dual test

The actual tangent-fiber wedge is smooth and compactly supported. Its
full-chart coefficient is the proved flat-coordinate wedge, in every
degree. This identifies regular currents with intrinsic integration.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace ANNS.CousinData.Cocycle
open ManifoldSimplexCurrents ManifoldExteriorDerivative ChartScalarReconstruction ExteriorPairing

variable {ι M G : Type*} {n r : ℕ} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)] [ContinuousSMul G (Fin r → ℂ)]
    (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {p q : ℕ}

local instance (k : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin k) x) := fun _ ↦ inferInstance
local instance (k : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := Fin n → ℝ) (Fin 1 → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := Fin n → ℝ) (Fin 1 → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := Fin n → ℝ) (Fin 1 → ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := Fin n → ℝ) (Trivial M (Fin 1 → ℂ)) (Fin k) x) := fun _ ↦ inferInstance
local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,Fin n → ℝ) x) := inferInstanceAs (NormedAddCommGroup (Fin n → ℝ))
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,Fin n → ℝ) x) := inferInstanceAs (NormedSpace ℝ (Fin n → ℝ))

def flatWedgeSection (α : BundleConnection.Primal.Forms A p) (β : BundleConnection.Forms A q) :
    Section (E := Fin n → ℝ) (M := M) (p+q) :=
  SmoothBundle.CoordinateCover.pairedSection α.val ((A.formCover (Fin q)).glue β)

theorem flatWedgeSection_coordinate (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (α : BundleConnection.Primal.Forms A p) (β : BundleConnection.Forms A q) (y : Fin n → ℝ) :
    coordinate a (c.flatWedgeSection hc A α β) y=
      wedgeFinRealCLM (c.flatPrimalCoordinate hc a α.val y)
        (c.flatCoordinate hc a ((A.formCover (Fin q)).glue β) y) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeAlgebraic (α.val (a.symm y)) ((A.formCover (Fin q)).glue β (a.symm y))
    (ChartTangentMaps.inverseTangent a y ∘ (v ∘ finSumFinEquiv))=
      wedgeAlgebraic (c.flatPrimalCoordinate hc a α.val y)
        (c.flatCoordinate hc a ((A.formCover (Fin q)).glue β) y) (v ∘ finSumFinEquiv)
  unfold flatPrimalCoordinate flatCoordinate
  rw [wedge_pullback]
  exact (congrArg (fun L ↦ L (ChartTangentMaps.inverseTangent a y ∘ (v ∘ finSumFinEquiv)))
    (wedge_frame_change (c.nativeFlatEquiv (F := Fin r → ℂ) hc (a.symm y))
      (α.val (a.symm y)) ((A.formCover (Fin q)).glue β (a.symm y)))).symm

theorem flatWedgeSection_smooth (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (α : BundleConnection.Primal.Forms A p) (β : BundleConnection.Forms A q) :
    ContDiffOn ℝ ∞ (coordinate a (c.flatWedgeSection hc A α β)) a.target := by
  have H := ((wedgeFinRealCLM (E := Fin n → ℝ) (F := Fin r → ℂ) (p := p) (q := q)).contDiff.comp_contDiffOn
    (c.flatPrimalCoordinate_smooth hc A a ha α)).clm_apply (c.flatCoordinate_smooth hc A a ha β)
  exact H.congr (fun y _ ↦ c.flatWedgeSection_coordinate hc A a α β y)

def flatWedgeForm (α : BundleConnection.Primal.Forms A p) (β : BundleConnection.Forms A q) :
    SmoothForms (m := p+q) D :=
  ofScalarSection D (c.flatWedgeSection hc A α β)
    (fun j ↦ c.flatWedgeSection_smooth hc A (D.chart j) (D.modelCover.chart_smooth j) α β)

theorem flatWedgeForm_scalar (α : BundleConnection.Primal.Forms A p) (β : BundleConnection.Forms A q) :
    scalarForm D (c.flatWedgeForm hc A D α β)=c.flatWedgeSection hc A α β :=
  scalarForm_ofScalarSection D _ _

theorem flatWedgeForm_supported (α : BundleConnection.Primal.Forms A p) (β : BundleConnection.Forms A q)
    {S : Set M} (hβ : β ∈ (A.formCover (Fin q)).supported S) :
    c.flatWedgeForm hc A D α β ∈ (D.formCover (Fin (p+q))).supported S := by
  intro x hx
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change scalarForm D (c.flatWedgeForm hc A D α β) x=0
  rw [c.flatWedgeForm_scalar]
  exact SmoothBundle.CoordinateCover.pairedSection_supported α.val ((A.formCover (Fin q)).glue β) hβ x hx

def flatWedgeTest (K : CompactExhaustion M) (α : BundleConnection.Primal.Forms A p)
    (β : FlatBundleCurrents.Tests A K q) : ManifoldCompactDeRham.Space D K (p+q) :=
  ⟨c.flatWedgeForm hc A D α β.val,by
    obtain ⟨S,hS,hβ⟩ := β.property
    exact ⟨S,hS,c.flatWedgeForm_supported hc A D α β.val hβ⟩⟩

theorem flatWedgeTest_chart (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) (hs : a.source=univ)
    (K : CompactExhaustion M) (α : BundleConnection.Primal.Forms A p)
    (β : FlatBundleCurrents.Tests A K q) (y : Fin n → ℝ) (v : Fin (p+q) → (Fin n → ℝ)) :
    ChartCompactForms.toTest D a ha hs K (c.flatWedgeTest hc A D K α β) y v=
      wedgeAlgebraic (c.flatPrimalToOpen hc A a ha α y) (c.flatToTest hc A a ha hs K β y)
        (v ∘ finSumFinEquiv) := by
  by_cases hy : y ∈ a.target
  · change toOpenForm a ha D (c.flatWedgeForm hc A D α β.val) y v=_
    rw [toOpenForm_apply a ha D _ hy,c.flatWedgeForm_scalar,c.flatWedgeSection_coordinate,
      c.flatPrimalToOpen_apply hc A a ha α hy]
    change _=wedgeAlgebraic _ (c.flatToOpen hc A a ha β.val y) _
    rw [c.flatToOpen_apply hc A a ha β.val hy]
    rfl
  · rw [(ChartCompactForms.toTest D a ha hs K (c.flatWedgeTest hc A D K α β)).zero_on_compl hy,
      (c.flatToTest hc A a ha hs K β).zero_on_compl hy]
    change 0=wedgeAlgebraic _ 0 _
    rw [← coefficient_eq_wedge,map_zero]

variable [T2Space M] [SigmaCompactSpace M]

theorem flatRegularCurrent_eq_intrinsic (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M) (hs : a.source=univ)
    (K : CompactExhaustion M) (b : Module.Basis (Fin p ⊕ Fin q) ℝ (Fin n → ℝ))
    (α : BundleConnection.Primal.Forms A p) (β : FlatBundleCurrents.Tests A K q) :
    c.flatRegularCurrent hc A a ha hs K b α β=
      FullChart.integrationCurrent a D ha hs (b.reindex finSumFinEquiv) volume K
        (c.flatWedgeTest hc A D K α β) := by
  rw [c.flatRegularCurrent_apply,FullChart.integrationCurrent_apply]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [c.flatWedgeTest_chart]
  congr 1
  ext i
  simp

end ANNS.CousinData.Cocycle
