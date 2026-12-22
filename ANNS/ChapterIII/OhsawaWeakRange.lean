module

public import ANNS.ChapterIII.OhsawaSeriesCriterion

/-! # ANNS III.2.196. A finite obstruction detected by scalar observations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1770000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

variable {ι : Type}

def WeakSums (D : V →ₗ[ℂ] Y) (e : ι → Y →ₗ[ℂ] ℂ) : Prop :=
  ∃ B : ℕ → ℕ → Set V, (∀ k x, ∃ m, x ∈ B k m) ∧
    ∀ x y, Controlled B x y → ∃ v : V, ∀ i, Tendsto
      (fun m => e i (D (seriesSum x y m))) atTop (𝓝 (e i (D v)))

def Separating (e : ι → Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ a b : Y, (∀ i, e i a = e i b) → a = b

theorem series_lift (D : V →ₗ[ℂ] Y) (A : E →ₗ[ℂ] Y) (j : F →ₗ[ℂ] Y)
    (f : E →ₗ[ℂ] F) (u : E → V) (lift : ∀ z, A z - j (f z) = D (u z))
    (x y : ℕ → E) (m : ℕ) :
    A (seriesSum x y m) - j (seriesSum (f ∘ x) (f ∘ y) m) =
      D (seriesSum (u ∘ x) (u ∘ y) m) := by
  rw [series_map,series_map,series_map]
  simp only [seriesSum, Function.comp_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_sub,← lift,← lift]
  congr 1
  abel

theorem continuous_lift [CompleteSpace E] [FiniteDimensional ℂ F]
    (D : V →ₗ[ℂ] Y) (A : E →ₗ[ℂ] Y) (j : F →ₗ[ℂ] Y)
    (f : E →ₗ[ℂ] F) (e : ι → Y →ₗ[ℂ] ℂ) (sep : Separating e)
    (s : WeakSums D e) (obs : ∀ i, Continuous ((e i).comp A))
    (u : E → V) (lift : ∀ z, A z - j (f z) = D (u z))
    (uniq : ∀ z w v, A z - j w = D v → f z = w) : Continuous f := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨B,c,L⟩ := s
  apply continuous_by_series f u B c
  intro x y ctrl z w hz hw
  obtain ⟨v,p⟩ := L _ _ ctrl
  apply uniq z w v
  apply sep
  intro i
  have h := ((obs i).tendsto z |>.comp hz).sub
    ((((e i).comp j).continuous_of_finiteDimensional.tendsto w).comp hw)
  rw [map_sub]
  refine tendsto_nhds_unique_of_eventuallyEq h (p i) (Eventually.of_forall fun m => ?_)
  change e i (A (seriesSum x y m)) - e i (j (seriesSum (f ∘ x) (f ∘ y) m)) = _
  rw [← map_sub,series_lift D A j f u lift]

end ANNS.ChapterIII.Ohsawa.ClosedRange

