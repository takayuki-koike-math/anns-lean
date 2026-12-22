module

public import ANNS.ChapterIII.SmoothingCommute
public import ANNS.ChapterIII.PshWeakLimit

/-! # ANNS III.2.82. Canonical plurisubharmonic representatives agree on overlaps and glue on arbitrary open sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

structure RepOn (U : Set (H n)) (f : H n → ℝ) (u : H n → WithBot ℝ) : Prop where
  psh : Psh U u
  ae : u =ᵐ[MeasureTheory.volume.restrict U] Plane.ofReal f

variable {w : H n → WithBot ℝ}

theorem RepOn.mono (h : RepOn U f u) (hs : V ⊆ U) : RepOn V f u :=
  ⟨h.psh.mono hs,ae_restrict_of_ae_restrict_of_subset hs h.ae⟩

theorem RepOn.unique (h : RepOn U f u) (h' : RepOn U f w) (ho : IsOpen U) : EqOn u w U :=
  unique_ae ho h.psh h'.psh (h.ae.trans h'.ae.symm)

theorem glue (h : ∀ x ∈ U,∃ V : Set (H n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
    ∃ u,RepOn V f u) : ∃ u,RepOn U f u := by
  choose! V ho hv hs u hu using h
  let w := fun x ↦ u x x
  have he (x) (hx : x ∈ U) : EqOn (u x) w (V x) := by
    intro y hy
    have hy' := hs x hx hy
    have h₁ := (hu x hx).mono (inter_subset_left (t := V y))
    have h₂ := (hu y hy').mono (inter_subset_right (s := V x))
    exact h₁.unique h₂ ((ho x hx).inter (ho y hy')) ⟨hy,hv y hy'⟩
  refine ⟨w,locality (fun x hx ↦ ⟨V x,ho x hx,hv x hx,(hu x hx).psh.congr (ho x hx) (he x hx)⟩),?_⟩
  apply ae_from_local
  intro x hx
  refine ⟨V x,(ho x hx).mem_nhds (hv x hx),?_⟩
  filter_upwards [(hu x hx).ae,ae_restrict_mem (ho x hx).measurableSet] with y hy hy'
  exact (he x hx hy').symm.trans hy

theorem RepOn.current (h : RepOn Ω f u) (hn : 1 ≤ n) (hf : LocallyIntegrableOn f Ω volume) :
    semipositiveHessian Ω f hn := current_of_psh hn hf h.psh h.ae

theorem psh_current (hn : 1 ≤ n) (hc : IsPreconnected (Ω : Set (H n))) (hu : Psh Ω u)
    (hne : ∃ x ∈ Ω,u x ≠ ⊥) :
    LocallyIntegrableOn (realValue u) Ω volume ∧ RepOn Ω (realValue u) u ∧
    semipositiveHessian Ω (realValue u) hn := by
  obtain ⟨hi,ha,_⟩ := proposition_2_82_L1 MeasureTheory.volume Ω.isOpen hc hu hne
  have he : RepOn Ω (realValue u) u := by
    refine ⟨hu,?_⟩
    filter_upwards [ha] with x hx
    obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hx
    simp [Plane.ofReal,realValue,← hb]
  exact ⟨hi,he,he.current hn hi⟩

end ANNS.ChapterIII.Plurisubharmonic.Representation
