module

public import ANNS.ChapterI.LocalParametrizedCurrents
public import ANNS.ChapterI.SmoothFieldTopology
public import ANNS.ChapterI.SimplexCurrents

/-! # Near-simplex parametrizations act on all smooth forms, toward I.8.20

The strong dual uses the compact-open topology of every actual derivative.
The parametrization is smooth only on an open neighborhood of the simplex.
General manifold targets and reparametrization by an orientation reversing
diffeomorphism are not asserted here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff

namespace ANNS.LocalParametrizedForms
open ExteriorPairing

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (σ : V → E) {U : Set V} (hU : IsOpen U) (hσ : ContDiffOn ℝ 1 σ U)
    (K : Compacts V) (hKU : (K : Set V) ⊆ U) (v : ι → V)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsLocallyFiniteMeasure μ]

def smoothCurrent : StrongDual ℂ (SmoothFields.Space E (Form E ℂ ι)) :=
  (current σ hU hσ K hKU v μ).comp (SmoothFields.valueCLM E (Form E ℂ ι))

theorem smoothCurrent_apply (η : SmoothFields.Space E (Form E ℂ ι)) :
    smoothCurrent σ hU hσ K hKU v μ η =
      ∫ x in K,η.val (σ x) (ParametrizedForms.derivativeFrame σ v x) ∂μ := rfl

theorem smoothCurrent_vanishes_off_image (η : SmoothFields.Space E (Form E ℂ ι))
    (hη : ∀ y ∈ σ '' (K : Set V),η.val y=0) :
    smoothCurrent σ hU hσ K hKU v μ η=0 :=
  current_vanishes_off_image σ hU hσ K hKU v μ η.val hη

/-- Reversing the parameter frame by a transposition changes the orientation sign. -/
theorem smoothCurrent_swap_frame [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    smoothCurrent σ hU hσ K hKU (v ∘ Equiv.swap i j) μ =
      -smoothCurrent σ hU hσ K hKU v μ := by
  ext η
  change (∫ x in K,η.val (σ x) (ParametrizedForms.derivativeFrame σ (v ∘ Equiv.swap i j) x) ∂μ)=
    -(∫ x in K,η.val (σ x) (ParametrizedForms.derivativeFrame σ v x) ∂μ)
  rw [← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦
    (η.val (σ x)).toAlternatingMap.map_swap (v := ParametrizedForms.derivativeFrame σ v x) hij)

end ANNS.LocalParametrizedForms

namespace ANNS.SmoothSimplexCurrents
open ExteriorPairing

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)

/-- A Euclidean-target simplex with a smooth extension only to a neighborhood. -/
structure NearSimplex where
  map : (Fin m → ℝ) → E
  neighborhood : Set (Fin m → ℝ)
  isOpen : IsOpen neighborhood
  contains : SimplexCurrents.simplex m ⊆ neighborhood
  smooth : ContDiffOn ℝ ∞ map neighborhood

variable {E m}

def ofGlobal (σ : SimplexCurrents.SmoothSimplex E m) : NearSimplex E m :=
  ⟨σ.val,univ,isOpen_univ,subset_univ _,σ.property.contDiffOn⟩

def testToSmooth (η : TestFunction (⊤ : Opens E) (Form E ℂ (Fin m)) ⊤) :
    SmoothFields.Space E (Form E ℂ (Fin m)) :=
  SmoothFields.ofContDiff E (Form E ℂ (Fin m)) η η.contDiff

def current (σ : NearSimplex E m) :
    StrongDual ℂ (SmoothFields.Space E (Form E ℂ (Fin m))) :=
  LocalParametrizedForms.smoothCurrent σ.map σ.isOpen (σ.smooth.of_le (by simp))
    (SimplexCurrents.domain m) σ.contains (Pi.basisFun ℝ (Fin m)) volume

theorem current_apply (σ : NearSimplex E m)
    (η : SmoothFields.Space E (Form E ℂ (Fin m))) :
    current σ η=∫ x in SimplexCurrents.simplex m,
      η.val (σ.map x) (fun i ↦ fderiv ℝ σ.map x (Pi.single i 1)) := by
  change (∫ x in SimplexCurrents.simplex m,
    η.val (σ.map x) (fun i ↦ fderiv ℝ σ.map x (Pi.basisFun ℝ (Fin m) i)))=_
  simp only [Pi.basisFun_apply]

theorem image_compact (σ : NearSimplex E m) :
    IsCompact (σ.map '' SimplexCurrents.simplex m) :=
  (SimplexCurrents.simplex_isCompact m).image_of_continuousOn
    (σ.smooth.continuousOn.mono σ.contains)

theorem current_vanishes_off_image (σ : NearSimplex E m)
    (η : SmoothFields.Space E (Form E ℂ (Fin m)))
    (hη : ∀ y ∈ σ.map '' SimplexCurrents.simplex m,η.val y=0) : current σ η=0 :=
  LocalParametrizedForms.smoothCurrent_vanishes_off_image σ.map σ.isOpen
    (σ.smooth.of_le (by simp)) (SimplexCurrents.domain m) σ.contains
    (Pi.basisFun ℝ (Fin m)) volume η hη

def chainCurrent : (NearSimplex E m →₀ ℂ) →ₗ[ℂ]
    StrongDual ℂ (SmoothFields.Space E (Form E ℂ (Fin m))) :=
  Finsupp.linearCombination ℂ current

theorem chainCurrent_single (σ : NearSimplex E m) (z : ℂ) :
    chainCurrent (Finsupp.single σ z)=z • current σ := by simp [chainCurrent]

/-- The all-smooth-form current agrees with the previously constructed LF test current. -/
theorem current_ofGlobal_on_test (σ : SimplexCurrents.SmoothSimplex E m)
    (η : TestFunction (⊤ : Opens E) (Form E ℂ (Fin m)) ⊤) :
    current (ofGlobal σ) (testToSmooth η)=
      SimplexCurrents.current σ.val (σ.property.of_le (by simp)) η := rfl

end ANNS.SmoothSimplexCurrents
