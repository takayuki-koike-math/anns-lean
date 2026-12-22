module

public import ANNSUedaBridge.SemipositiveUnit

/-! # ANNS V.2.1. The logarithm of the inverse squared norm of the canonical section. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)
variable {φ θ : J → X → ℝ} {i j : J}

/-- Smooth semipositive weights on the given part of the divisor atlas. -/
structure Weights (D : Divisor E Z J) (U : Set X) (φ : J → X → ℝ) : Prop where
  potential : ∀ i, Potential E (D.patch i ∩ U) (φ i)
  law : ∀ i j x, x ∈ D.patch i → x ∈ D.patch j → x ∈ U →
    φ i x = φ j x + logSq (D.unit i j x)

theorem weights_iff (ho : IsOpen U) (hz : Z ⊆ U) :
    Weights D U φ ↔ PshMetric (D.restrict ho hz) (fun i => Plane.ofReal (φ i)) ∧
      ∀ i, ContMDiffOn Iᵣ 𝓘(ℝ) ∞ (φ i) (D.patch i ∩ U) := by
  constructor
  · intro h
    refine ⟨⟨fun i => (h.potential i).psh,?_⟩,fun i => (h.potential i).smooth⟩
    intro i j x hx
    exact (congrArg (fun z : ℝ => (z : WithBot ℝ)) (h.law i j x hx.1.1 hx.2.1 hx.1.2)).trans
      (WithBot.coe_add _ _)
  rintro ⟨h,k⟩
  refine ⟨fun i => ⟨k i,h.psh i⟩,?_⟩
  intro i j x hi hj hx
  apply WithBot.coe_eq_coe.mp
  exact (h.change i j x ⟨⟨hi,hx⟩,hj,hx⟩).trans (WithBot.coe_add _ _).symm

namespace Divisor
variable (D : Divisor E Z J)
def charts := ⋃ i, D.patch i
theorem charts_open : IsOpen D.charts := isOpen_iUnion D.op
def psi (φ : J → X → ℝ) (x : X) :=
  if h : ∃ i, x ∈ D.patch i then φ h.choose x - logSq (D.eqn h.choose x) else 0

end Divisor

namespace Weights
variable (h : Weights D U φ)
include h

theorem restrict (hi : V ⊆ U) : Weights D V φ :=
  ⟨fun i => (h.potential i).mono (inter_subset_inter_right _ hi),
    fun i j x a b c => h.law i j x a b (hi c)⟩

theorem formula (hi : x ∈ D.patch i) (hx : x ∈ U) (hn : x ∉ Z) :
    D.psi φ x = φ i x - logSq (D.eqn i x) := by
  have e : ∃ j, x ∈ D.patch j := ⟨i,hi⟩
  rw [Divisor.psi,dite_eq_left e,h.law _ i _ e.choose_spec hi hx,
    D.relation _ i _ ⟨e.choose_spec,hi⟩,logSq_mul
      (D.nonzero _ i _ ⟨e.choose_spec,hi⟩) (D.nz _ _ ⟨hi,hn⟩)]
  ring

theorem psh (ho : IsOpen U) :
    Potential E ((D.charts ∩ U) \ Z) (D.psi φ) := by
  apply Potential.local_of_eq
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1.1
  let V := (D.patch i \ Z) ∩ U
  have hv : V ⊆ D.patch i ∩ U := fun _ hy => ⟨hy.1.1,hy.2⟩
  refine ⟨V,_,(D.open_diff i).inter ho,⟨⟨hi,hx.2⟩,hx.1.2⟩,
    ((h.potential i).mono hv).add ((D.log_pair i).2.mono inter_subset_left),?_⟩
  intro y hy
  rw [h.formula hy.1.1 hy.2 hy.1.2,sub_eq_add_neg]

end Weights

end
end ANNS.ChapterV.DiscWeights
