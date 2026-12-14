module

public import ANNS.ChapterI.GermStalk
public import ANNS.ChapterI.GermTaylor

/-! # ANNS I.9.2(i) — the convergent power series ring and the Taylor equivalence
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.HolomorphicGerm

open PowerSeries
variable {c : ℂ} {P : PowerSeries ℂ}

def Converges (P : PowerSeries ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), Summable (term P z)

theorem convergence_iff : Converges P ↔
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → Summable (fun n ↦ coeff n P * z ^ n) := by
  rw [Converges,Filter.eventually_iff,Metric.mem_nhds_iff]
  simp only [subset_def,mem_ball,dist_zero_right,mem_ofPred]
  simp_rw [show ∀ z,term P z = fun n ↦ coeff n P * z ^ n from
    fun z ↦ funext fun n ↦ mul_comm _ _]

def evaluate (P : PowerSeries ℂ) (c z : ℂ) : ℂ := ∑' n, term P (z-c) n

theorem evaluate_expands (h : Converges P) (c : ℂ) : Expands c (evaluate P c) P := by
  have hh : Tendsto (fun z : ℂ ↦ z-c) (𝓝 c) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (continuousAt_id (x := c)).sub_const c
  filter_upwards [hh.eventually h] with z hz using hz.hasSum

theorem taylor_range (c : ℂ) : P ∈ (taylor c).range ↔ Converges P := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨f,hf,rfl⟩ := represent a
    have h : Expands c f (taylor c (germ hf)) := expand hf
    have h' := hasFPowerSeriesAt_iff.mp (expands_iff.mp h)
    simp only [coeff_series,smul_eq_mul] at h'
    filter_upwards [h'] with z hz using hz.summable
  · intro h
    have he := evaluate_expands h c
    exact ⟨germ (expands_iff.mp he).analyticAt,coefficients_eq _ he⟩

/-- The subring of ℂ⟦X⟧ with nonzero radius of convergence. -/
def convergent : Subring (PowerSeries ℂ) := (taylor 0).range

theorem mem_convergent : P ∈ convergent ↔ Converges P := taylor_range 0

def variableSeries : convergent :=
  ⟨X,w 0,taylor_w⟩

def toSeries (c : ℂ) : O c →+* convergent :=
  (taylor c).codRestrict convergent fun a ↦
    mem_convergent.mpr ((taylor_range c).mp ⟨a,rfl⟩)

def taylorEquiv (c : ℂ) : O c ≃+* convergent :=
  RingEquiv.ofBijective (toSeries c) (by
    constructor
    · intro x y he
      exact taylor_injective c (congrArg Subtype.val he)
    · intro x
      obtain ⟨a,ha⟩ := (taylor_range c).mpr (mem_convergent.mp x.property)
      exact ⟨a,Subtype.ext ha⟩)

theorem taylorEquiv_w (c : ℂ) : taylorEquiv c (w c) = variableSeries := Subtype.ext taylor_w

theorem evaluation (p : convergent) (c : ℂ) :
    (taylorEquiv c).symm p =
      germ (expands_iff.mp (evaluate_expands (mem_convergent.mp p.property) c)).analyticAt := by
  apply (taylorEquiv c).injective
  rw [RingEquiv.apply_symm_apply]
  exact Subtype.ext (coefficients_eq _ (evaluate_expands (mem_convergent.mp p.property) c)).symm

variable {U : Set ℂ} (h : U ∈ 𝓝 c)

/-- The quotient specified in the question, for any open domain containing c. -/
def mini_exercise_9_2_i : Stalk h ≃+* convergent :=
  (stalkEquiv h).trans (taylorEquiv c)

def coordinateSection (ho : IsOpen U) (hc : c ∈ U) : Section U c :=
  ⟨U,Subset.rfl,ho,hc,fun z ↦ z-c,(differentiable_id.sub_const c).differentiableOn⟩

theorem variable_to_coordinate (ho : IsOpen U) (hc : c ∈ U) :
    (mini_exercise_9_2_i h).symm variableSeries = mk h (coordinateSection ho hc) := by
  apply (mini_exercise_9_2_i h).injective
  rw [RingEquiv.apply_symm_apply]
  exact (taylorEquiv_w c).symm

end ANNS.HolomorphicGerm
