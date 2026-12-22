module

public import ANNS.ChapterIII.DistributionDeRham
public import ANNS.ChapterIII.DivisorMetricCurrent

/-! # ANNS III.2.139–140. The global dᶜ of a locally integrable potential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

open DivisorMetric (potential dd)
open Hypersurface (lift)

theorem potential_eq {f g : H n → ℝ} (hf : L1 U f) (hg : L1 U g)
    (he : EqOn f g (U : Set _)) : potential U f = potential U g := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [potential,potential,regular_integral hf,regular_integral hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
  rw [lift,lift,he hz]

theorem transport_potential (h : Biholomorphic F G U W) {f : H n → ℝ} {g : H m → ℝ}
    (hf : L1 U f) (hg : L1 W g) (he : EqOn f (g ∘ F) (U : Set _)) :
    transport h (potential W g ⊗ₜ[ℂ] 1) = potential U f ⊗ₜ[ℂ] 1 := by
  by_cases hn : (U : Set (H n)).Nonempty
  · obtain rfl := h.dimension hn
    have hi : L1 U (g ∘ F) := hf.congr ((ae_restrict_mem U.isOpen.measurableSet).mono fun _ hz => he hz)
    rw [same_dim,potential_eq hf hi he]
    exact pull_regular h hg hi
  exact empty_eq hn _ _

def Integrable (P : Presentation A V r) (u : X → ℝ) :=
  ∀ a : P.Display,L1 a.domain (u ∘ a.e.symm)

variable {u : X → ℝ} (hi : Integrable P u)

include hi in
theorem pull_potential (h : a.base ≤ b.base) :
    a.pullDistribution b h (potential b.domain (u ∘ b.e.symm) ⊗ₜ[ℂ] 1) =
      potential a.domain (u ∘ a.e.symm) ⊗ₜ[ℂ] 1 := by
  rw [Display.pullDistribution,LinearMap.comp_apply,potential,
    Plurisubharmonic.PotentialCurrent.restrict,TensorProduct.map_tmul,
    LinearMap.id_apply,Plurisubharmonic.PotentialCurrent.restrict_regular _ (hi b)]
  refine transport_potential (a.overlap b h) (hi a) (hi (b.cut a.base)) ?_
  intro z hz
  change u (a.e.symm z) = u (b.e.symm (b.e (a.e.symm z)))
  rw [b.e.left_inv (b.source (h (a.from_domain hz)))]

def primitive : Forms P 1 :=
  ⟨fun a => dc (currentDirection a.domain) (potential a.domain (u ∘ a.e.symm) ⊗ₜ[ℂ] 1),by
    refine ⟨fun a b e => ?_,fun a => conjugate_diff _⟩
    rw [pull_dc,pull_potential a b hi e]⟩

theorem dd_global :
    (boundary P 1 (primitive hi)).val.val a = dd a.domain (u ∘ a.e.symm) := rfl

end ANNS.ChapterIII.ComplexGeometry.CurrentDR