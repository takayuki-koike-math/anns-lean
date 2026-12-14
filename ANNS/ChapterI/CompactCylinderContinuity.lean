module

public import ANNS.ChapterI.VectorTestFunctionTopology
public import ANNS.ChapterI.CompactCylinderLinearMaps
public import ANNS.ChapterI.CylinderZeroHomotopy

/-! # LF continuity of the compact cylinder homotopy (I.8.46, I.8.52)

The existing integral, Thom and corrected homotopy operators are proved
continuous on mathlib's actual test-function LF spaces. Uniform fixed-support
bounds and the proved complete fixed-stage closed-graph criterion supply the
continuity; there is no continuity or seminorm-estimate input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions
namespace ANNS.CompactCylinder
open FormHomotopy ExteriorDerivative MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] {p : ℕ}

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem allSlice_integrable (η : ℝ × E → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F)
    (hη : Continuous η) (x : E) (t : ℝ) :
    IntervalIntegrable (fun s ↦ timeContraction (η (s,x))) volume 0 t :=
  ((timeContraction (E := E) (F := F) (p := p)).continuous.comp
    (hη.comp (show Continuous (fun s : ℝ ↦ (s,x)) from
      continuous_id.prodMk continuous_const))).intervalIntegrable 0 t

def boundedSliceIntegral (x : E) (t : ℝ) :
    BoundedContinuousFunction (ℝ × E) ((ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) →L[ℂ]
      (E [⋀^Fin p]→L[ℝ] F) :=
  let L : BoundedContinuousFunction (ℝ × E) ((ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) →ₗ[ℂ]
      (E [⋀^Fin p]→L[ℝ] F) :=
    { toFun η := ∫ s in (0 : ℝ)..t,timeContraction (η (s,x))
      map_add' η ζ := by
        simp only [add_apply,map_add]
        exact intervalIntegral.integral_add
          (allSlice_integrable η η.continuous x t)
          (allSlice_integrable ζ ζ.continuous x t)
      map_smul' c η := by
        simp only [smul_apply,timeContraction_complex_smul,
          intervalIntegral.integral_smul, RingHom.id_apply] }
  L.mkContinuous (‖timeContraction (E := E) (F := F) (p := p)‖ * |t|) (fun η ↦ by
      have h : ‖∫ s in (0 : ℝ)..t,timeContraction (η (s,x))‖ ≤
          (‖timeContraction (E := E) (F := F) (p := p)‖ * ‖η‖) * |t-0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ ↦
          (timeContraction.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (η.norm_coe_le_norm (s,x)) (norm_nonneg _)))
      change ‖∫ s in (0 : ℝ)..t,timeContraction (η (s,x))‖ ≤ _
      simpa only [sub_zero,mul_right_comm] using h)

omit [CompleteSpace F] in
theorem fixedSliceIntegral_continuous (K : Compacts (ℝ × E)) (x : E) (t : ℝ) :
    Continuous (fun η : SmoothVectorSupported.Space
      (F := (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) K ↦
        ∫ s in (0 : ℝ)..t,timeContraction (η (s,x))) := by
  let B : SmoothVectorSupported.Space (F := (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) K →L[ℂ]
      BoundedContinuousFunction (ℝ × E) ((ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) :=
    ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ
  exact ((boundedSliceIntegral (F := F) (p := p) x t).comp B).continuous

omit [CompleteSpace F] in
theorem horizontalLift_complex_smul (c : ℂ) (a : E [⋀^Fin p]→L[ℝ] F) :
    horizontalLift (c • a)=c • horizontalLift a := by ext v; rfl

def homotopyLM (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) :
    Tests (ℝ × E) F (p+1) (cylinder U) →ₗ[ℂ] Tests (ℝ × E) F p (cylinder U) where
  toFun := homotopy U θ hθ
  map_add' η ζ := by
    apply TestFunction.ext
    intro z
    change horizontalLift ((∫ s in (0 : ℝ)..z.1,timeContraction (η (s,z.2)+ζ (s,z.2)))-
      (∫ s in (0 : ℝ)..z.1,θ s) • (∫ s in (0 : ℝ)..1,timeContraction (η (s,z.2)+ζ (s,z.2))))=_
    simp only [map_add]
    rw [intervalIntegral.integral_add
      (allSlice_integrable η η.continuous z.2 z.1)
      (allSlice_integrable ζ ζ.continuous z.2 z.1),
      intervalIntegral.integral_add (slice_integrable U η z.2) (slice_integrable U ζ z.2),
      smul_add,add_sub_add_comm,map_add]
    rfl
  map_smul' c η := by
    apply TestFunction.ext
    intro z
    change horizontalLift ((∫ s in (0 : ℝ)..z.1,timeContraction (c • η (s,z.2)))-
      (∫ s in (0 : ℝ)..z.1,θ s) • (∫ s in (0 : ℝ)..1,timeContraction (c • η (s,z.2))))=_
    simp only [timeContraction_complex_smul,intervalIntegral.integral_smul]
    rw [smul_comm,← smul_sub,horizontalLift_complex_smul]
    rfl

omit [CompleteSpace F] in
theorem homotopy_fixedSupport (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (K : Compacts (ℝ × E))
    (hKU : (K : Set (ℝ × E)) ⊆ cylinder U) :
    ∃ L : Compacts (ℝ × E),(L : Set (ℝ × E)) ⊆ cylinder U ∧
      ∀ η : SmoothVectorSupported.Space (F := (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F) K,
        tsupport (homotopyLM U θ hθ (TestFunction.ofSupportedIn hKU η)) ⊆ L := by
  have hsub : tsupport θ ∪ Prod.fst '' (K : Set (ℝ × E)) ⊆ Ioo (0 : ℝ) 1 := by
    rintro t (ht | ⟨z,hz,rfl⟩)
    · exact θ.tsupport_subset ht
    · exact (hKU hz).1
  obtain ⟨a,b,ha,hb,hK⟩ := ParameterPrimitive.compact_interval_bounds
    (θ.hasCompactSupport.union (K.isCompact.image continuous_fst)) hsub
  let L : Compacts (ℝ × E) := ⟨Icc a b ×ˢ (Prod.snd '' (K : Set (ℝ × E))),
    isCompact_Icc.prod (K.isCompact.image continuous_snd)⟩
  refine ⟨L,?_,?_⟩
  · rintro z ⟨ht,⟨y,hy,hxy⟩⟩
    exact ⟨⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩,hxy ▸ (hKU hy).2⟩
  · intro η
    have hs : tsupport (TestFunction.ofSupportedIn hKU η) ⊆ (K : Set (ℝ × E)) := η.tsupport_subset
    exact (corrected_support_bound U θ hθ (TestFunction.ofSupportedIn hKU η) ha hb
      (fun _ hx ↦ hK (Or.inl hx)) (fun _ hx ↦ hK (Or.inr (image_mono hs hx)))).trans
        (prod_mono (Subset.refl _) (image_mono hs))

theorem homotopy_continuous (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) : Continuous (homotopyLM (F := F) (p := p) U θ hθ) := by
  apply VectorTestFunctions.continuous_of_fixedSupport
  · exact homotopy_fixedSupport U θ hθ
  · intro K hKU z
    exact (horizontalLift (E := E) (F := F) (p := p)).continuous.comp
      ((fixedSliceIntegral_continuous K z.2 z.1).sub
        ((fixedSliceIntegral_continuous K z.2 1).const_smul (∫ s in (0 : ℝ)..z.1,θ s)))

def homotopyCLM (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) :
    Tests (ℝ × E) F (p+1) (cylinder U) →L[ℂ] Tests (ℝ × E) F p (cylinder U) :=
  ⟨homotopyLM U θ hθ,homotopy_continuous U θ hθ⟩

theorem integrate_continuous (U : Opens E) : Continuous (integrateLM (F := F) (p := p) U) := by
  apply VectorTestFunctions.continuous_of_fixedSupport
  · intro K hKU
    refine ⟨⟨Prod.snd '' (K : Set (ℝ × E)),K.isCompact.image continuous_snd⟩,?_,?_⟩
    · rintro x ⟨z,hz,rfl⟩
      exact (hKU hz).2
    · intro η
      exact (integral_support (TestFunction.ofSupportedIn hKU η).hasCompactSupport 0 1).trans
        (image_mono η.tsupport_subset)
  · intro K hKU x
    exact fixedSliceIntegral_continuous K x 1

def integrateCLM (U : Opens E) :
    Tests (ℝ × E) F (p+1) (cylinder U) →L[ℂ] Tests E F p U :=
  ⟨integrateLM U,integrate_continuous U⟩

theorem thom_continuous (U : Opens E) (θ : TestFunction interval ℝ ⊤) :
    Continuous (thomLM (F := F) (p := p) U θ) := by
  apply VectorTestFunctions.continuous_of_fixedSupport
  · intro K hKU
    refine ⟨⟨tsupport θ ×ˢ (K : Set E),θ.hasCompactSupport.prod K.isCompact⟩,
      prod_mono θ.tsupport_subset hKU,?_⟩
    intro η
    exact (thom_support θ (TestFunction.ofSupportedIn hKU η)).trans
      (prod_mono (Subset.refl _) η.tsupport_subset)
  · intro K hKU z
    exact (timeWedge (E := E) (F := F) (p := p)).continuous.comp
      ((show Continuous (fun η : SmoothVectorSupported.Space (F := E [⋀^Fin p]→L[ℝ] F) K ↦ η z.2)
        from continuous_eval_const z.2).const_smul (θ z.1))

def thomCLM (U : Opens E) (θ : TestFunction interval ℝ ⊤) :
    Tests E F p U →L[ℂ] Tests (ℝ × E) F (p+1) (cylinder U) :=
  ⟨thomLM U θ,thom_continuous U θ⟩

end ANNS.CompactCylinder


