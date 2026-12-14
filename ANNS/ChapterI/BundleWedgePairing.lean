module

public import ANNS.ChapterI.BundleWedgeSections
public import ANNS.ChapterI.ExteriorActionPairing
public import ANNS.ChapterI.AdaptedFormCurrents
public import ANNS.ChapterI.ExteriorActionL1

/-! # Exterior action on locally integrable bundle forms

Boundedness of the smooth factor on compact subsets and the bilinear Lp
estimate give local integrability. The pairing identity is pointwise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p q k : ℕ}

local instance instRegWModelGroup (p : ℕ) :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instRegWModelComplex (p : ℕ) :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instRegWModelReal (p : ℕ) :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instRegWFiberGroup (p : ℕ) :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

local instance instRegWTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance instRegWTangentReal (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)
local instance instRegWTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

def actionLeftBasis (v : Module.Basis (Fin (p+k+q)) ℝ E) :
    Module.Basis (Fin (p+k) ⊕ Fin q) ℝ E :=
  v.reindex finSumFinEquiv.symm

def actionRightBasis (v : Module.Basis (Fin (p+k+q)) ℝ E) :
    Module.Basis (Fin k ⊕ Fin (p+q)) ℝ E :=
  v.reindex (finSumFinEquiv.trans (finCongr (show k+(p+q)=p+k+q by omega))).symm

omit [FiniteDimensional ℝ E] in
theorem actionLeftBasis_frame (v : Module.Basis (Fin (p+k+q)) ℝ E) :
    (actionLeftBasis (p := p) (k := k) (q := q) v : (Fin (p+k) ⊕ Fin q) → E)=
      v ∘ finSumFinEquiv := by
  funext j
  simp [actionLeftBasis]

omit [FiniteDimensional ℝ E] in
theorem actionRightBasis_frame (v : Module.Basis (Fin (p+k+q)) ℝ E) :
    (actionRightBasis (p := p) (k := k) (q := q) v : (Fin k ⊕ Fin (p+q)) → E)=
      v ∘ finCongr (show k+(p+q)=p+k+q by omega) ∘ finSumFinEquiv := by
  funext j
  simp [actionRightBasis]

variable (a : ManifoldExteriorDerivative.Section (E := E) (M := M) p)
    (ha : ∀ j,ContDiffOn ℝ ∞ (ManifoldExteriorDerivative.coordinate (A.chart j) a) (A.chart j).target)


variable (v : Module.Basis (Fin (p+k+q)) ℝ E)
    (b : Primal.Section (E := E) (B := B) k)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (hb : ∀ j,LocallyIntegrableOn (A.coefficientCover.formCoordinate b j) (A.chart j).target μ)

include ha hb in
omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem action_locallyIntegrable (j : A.Index) :
    LocallyIntegrableOn (A.coefficientCover.formCoordinate (primalWedge a b) j) (A.chart j).target μ := by
  change LocallyIntegrableOn (Primal.coordinate A (primalWedge a b) j) (A.chart j).target μ
  rw [show Primal.coordinate A (primalWedge a b) j=fun y ↦
      ExteriorAction.act (ManifoldExteriorDerivative.coordinate (A.chart j) a y)
        (Primal.coordinate A b j y) from funext (primalWedge_coordinate A a b j)]
  exact ExteriorAction.locallyIntegrable μ (A.chart j).open_target _ _ (ha j).continuousOn (hb j)

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
  [MeasurableSpace E] [BorelSpace E] in
theorem action_pairing (c : Section (E := E) (B := B) q) :
    A.coefficientCover.pairedFormCoefficients (actionLeftBasis (p := p) (k := k) v) (primalWedge a b) c=
    ((-1 : ℂ)^(p*k)) • A.coefficientCover.pairedFormCoefficients
      (actionRightBasis (p := p) (q := q) v) b (scalarWedge a c) := by
  funext j y
  change ExteriorPairing.wedgeAlgebraic (Primal.coordinate A (primalWedge a b) j y) (coordinate A c j y)
    (actionLeftBasis (p := p) (k := k) v) =
    (-1 : ℂ)^(p*k)*ExteriorPairing.wedgeAlgebraic (Primal.coordinate A b j y)
      (coordinate A (scalarWedge a c) j y) (actionRightBasis (p := p) (q := q) v)
  rw [primalWedge_coordinate,scalarWedge_coordinate,actionLeftBasis_frame,actionRightBasis_frame]
  exact ExteriorAction.move_scalar _ _ _ _

end ANNS.BundleConnection
