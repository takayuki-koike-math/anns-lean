module

public import ANNS.ChapterIII.RegularFiberIntegral
public import ANNS.ChapterIII.RegularSheetArea

/-! # ANNS III.2.99. A signed density and its variation pushed forward from a single sheet. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}

namespace Sheet

variable (P : Sheet p S g) {f : Model p → ℂ}

theorem signed_area (L : H n →L[ℂ] H p)
    (hw : ∀ x ∈ S, w x ≠ 0 → x ∈ P.param '' P.domain)
    (hf : IntegrableOn f P.domain volume)
    (he : ∀ z ∈ P.domain, f z = jac L (P.frame z) • w (P.param z)) :
    SumIntegral volume (row S (Source.base L ∘ g) w) (∫ z in P.domain, f z) := by
  let F := Source.base L ∘ g ∘ P.param
  have hq : EqOn f (Slicing.weighted F (w ∘ P.param)) P.domain := by
    intro z hz
    rw [he z hz]
    unfold Slicing.weighted F
    rw [P.det L z hz,abs_of_nonneg (jac_nonneg _ _)]
    rfl
  rw [setIntegral_congr_fun P.isOpen.measurableSet hq]
  have h := Slicing.area P.isOpen (P.smooth L) (hf.congr_fun hq P.isOpen.measurableSet)
  exact reindex h P.param P.inj P.maps (fun _ _ => rfl) (fun _ _ => rfl) hw

theorem absolute_area (L : H n →L[ℂ] H p)
    (hw : ∀ x ∈ S, w x ≠ 0 → x ∈ P.param '' P.domain)
    (hf : IntegrableOn f P.domain volume)
    (he : ∀ z ∈ P.domain, f z = jac L (P.frame z) • w (P.param z)) :
    SumIntegral volume (fun y x => (‖row S (Source.base L ∘ g) w y x‖ : ℂ))
      (↑(∫ z in P.domain, ‖f z‖) : ℂ) := by
  have hq : (fun y x => (‖row S (Source.base L ∘ g) w y x‖ : ℂ)) =
      row S (Source.base L ∘ g) (fun x => ↑‖w x‖) := by
    funext y x
    unfold row
    split <;> simp
  rw [hq,← integral_complex_ofReal]
  apply P.signed_area L _ hf.norm.ofReal
  · intro z hz
    rw [he z hz,norm_smul,Real.norm_of_nonneg (jac_nonneg _ _),Complex.real_smul]
    exact Complex.ofReal_mul _ _
  · exact fun x hx hn => hw x hx (by simpa using hn)

end Sheet

end ANNS.ChapterIII.RegularIntegration

