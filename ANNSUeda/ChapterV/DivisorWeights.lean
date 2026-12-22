module

public import ANNSUeda.ChapterV.LogCorrection

/-! # ANNS V.4.4–5. Divisor data, singular metrics and intrinsic excess off the support. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

/-- A divisor on an open neighborhood of its support. The model records the
actual transition units, allowing arbitrary multiplicities and singular support. -/
structure Divisor (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (Z : Set X) (J : Type) where
  patch : J → Set X
  op : ∀ i, IsOpen (patch i)
  cover : Z ⊆ ⋃ i,patch i
  thin : interior Z = ∅
  eqn : J → X → ℂ
  hol : ∀ i,ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (eqn i) (patch i)
  vanishes : ∀ i x,x ∈ patch i → (eqn i x = 0 ↔ x ∈ Z)
  unit : J → J → X → ℂ
  hol_unit : ∀ i j,ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (unit i j) (patch i ∩ patch j)
  nonzero : ∀ i j x,x ∈ patch i ∩ patch j → unit i j x ≠ 0
  law : ∀ i j k x,x ∈ patch i ∩ patch j ∩ patch k → unit i j x * unit j k x = unit i k x
  relation : ∀ i j x,x ∈ patch i ∩ patch j → eqn i x = unit i j x * eqn j x

/-- Weights of a singular Hermitian metric of semipositive curvature on the
divisor line. We use the canonical upper-semicontinuous representatives. -/
structure PshMetric {J : Type} (D : Divisor E Z J) (φ : J → X → WithBot ℝ) : Prop where
  psh : ∀ i,On E (D.patch i) (φ i)
  change : ∀ i j x,x ∈ D.patch i ∩ D.patch j →
    φ i x = φ j x + ↑(logSq (D.unit i j x))

variable {J : Type} {D : Divisor E Z J}
  {φ : J → X → WithBot ℝ}

namespace Divisor
variable (D : Divisor E Z J)

theorem nz (i : J) (x : X) (hx : x ∈ D.patch i \ Z) : D.eqn i x ≠ 0 :=
  fun h => hx.2 ((D.vanishes i x hx.1).mp h)

theorem open_diff (i : J) : IsOpen (D.patch i \ Z) := by
  rw [show D.patch i \ Z = D.patch i ∩ D.eqn i ⁻¹' ({0} : Set ℂ)ᶜ from
    Set.ext fun x => and_congr_right fun hx => not_congr (D.vanishes i x hx).symm]
  exact (D.hol i).continuousOn.isOpen_inter_preimage (D.op i) isClosed_singleton.isOpen_compl

open scoped Classical in
def excess (φ : J → X → WithBot ℝ) (x : X) : ℝ :=
  if h : ∃ i, x ∈ D.patch i then positive (φ h.choose x + ↑(-logSq (D.eqn h.choose x))) else 0

theorem excess_nonneg (φ : J → X → WithBot ℝ) (x : X) : 0 ≤ D.excess φ x := by
  unfold excess
  split
  · exact positive_nonneg _
  · exact le_rfl

end Divisor

namespace PshMetric

theorem agree (h : PshMetric D φ) (i j : J) (x : X)
    (hx : x ∈ D.patch i ∩ D.patch j) (hz : x ∉ Z) :
    φ i x + ↑(-logSq (D.eqn i x)) = φ j x + ↑(-logSq (D.eqn j x)) := by
  rw [h.change i j x hx,D.relation i j x hx,logSq_mul (D.nonzero i j x hx)
    (D.nz _ _ ⟨hx.2,hz⟩),add_assoc,← WithBot.coe_add]
  congr 2
  ring

theorem formula (h : PshMetric D φ) (i : J) (x : X) (hx : x ∈ D.patch i \ Z) :
    D.excess φ x = positive (φ i x + ↑(-logSq (D.eqn i x))) := by
  have hh : ∃ j,x ∈ D.patch j := ⟨i,hx.1⟩
  rw [Divisor.excess,dite_eq_left hh,h.agree _ i x ⟨hh.choose_spec,hx.1⟩ hx.2]

theorem psh_excess (h : PshMetric D φ) :
    On E ((⋃ i, D.patch i) \ Z) (Plane.ofReal (D.excess φ)) := by
  apply On.local_of_eq
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  refine ⟨D.patch i \ Z,Plane.ofReal (fun y => positive (φ i y + ↑(-logSq (D.eqn i y)))),
    D.open_diff i,⟨hi,hx.2⟩,?_,?_⟩
  · exact ((h.psh i).mono sdiff_subset).excess (D.open_diff i)
      ((D.hol i).mono sdiff_subset) (D.nz i)
  · intro y hy
    exact congrArg (fun v : ℝ => (v : WithBot ℝ)) (h.formula i y hy)

end PshMetric

end DiscWeights

end
end ANNS.ChapterV
