module

public import ANNS.ChapterIII.FiberIntrinsicRate
public import Oka.Bounded

/-! # ANNS III.2.206–208. Locally normally convergent holomorphic series in product charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}

variable {u : ℕ → X → ℂ → ℂ}

theorem ProductHol.of_base {f : X → ℂ} (A : Opens ℂ) (h : ∀ x ∈ W, B.Good f x) :
    ProductHol B W A (fun x _ => f x) := by
  intro y v hv
  exact (Atlas.good_coords (B.admits_chart y) h _ hv.1).comp (analyticAt_fst (𝕜 := ℂ))

theorem ProductHol.mul (h : ProductHol B W A F) (k : ProductHol B W A G) :
    ProductHol B W A (fun x z => F x z * G x z) :=
  fun y v hv => (h y v hv).mul (k y v hv)

theorem ProductHol.tsum (h : ∀ n, ProductHol B W A (u n))
    {M : ℕ → ℝ} (hm : Summable M)
    (b : ∀ n x, x ∈ W → ∀ w ∈ A, ‖u n x w‖ ≤ M n) :
    ProductHol B W A (fun x w => ∑' n, u n x w) := by
  intro y
  let L := ComplexTangent.H (B.chart y).dim × ℂ
  let V := window B W y ×ˢ (A : Set ℂ)
  have hv : IsOpen V := (window_open B W y).prod A.isOpen
  let f (n : ℕ) : L → ℂ := uncurry (u n ∘ (B.chart y).e.symm)
  have d (n : ℕ) : DifferentiableOn ℂ (f n) V :=
    fun z hz => (h n y z hz).differentiableAt.differentiableWithinAt
  have k (n : ℕ) (z : L) (hz : z ∈ V) : ‖f n z‖ ≤ M n := b n _ hz.1.2 _ hz.2
  let := FiniteDimensional.proper ℂ L
  apply Oka.Cauchy.analyticOnNhd_of_differentiableOn hv
  exact (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv hv
    (fun i => DifferentiableOn.fun_sum (fun j _ => d j))
    (tendstoUniformlyOn_tsum_nat (f := f) hm k).tendstoLocallyUniformlyOn).1

def Normal (W : Opens X) (A : Opens ℂ) (u : ℕ → X → ℂ → ℂ) : Prop :=
  ∀ w ∈ A, ∃ V : Opens ℂ, w ∈ V ∧ V ≤ A ∧ ∃ M : ℕ → ℝ, Summable M ∧
    ∀ n x, x ∈ W → ∀ z ∈ V, ‖u n x z‖ ≤ M n

theorem Normal.sum (k : Normal W A u) (h : ∀ n, ProductHol B W A (u n)) :
    ProductHol B W A (fun x w => ∑' n, u n x w) ∧
      ∀ x ∈ W, ∀ w ∈ A, HasSum (fun n => u n x w) (∑' n, u n x w) := by
  constructor
  · intro x v hv
    obtain ⟨V,hv',le,M,hm,b⟩ := k _ hv.2
    exact ProductHol.tsum (fun n => (h n).mono le_rfl le) hm b x v ⟨hv.1,hv'⟩
  intro x hx w hw
  obtain ⟨V,hv,_,M,hm,b⟩ := k w hw
  exact (Summable.of_norm_bounded hm (fun n => b n x hx w hv)).hasSum

end ANNS.ChapterIII.FiberExpansion
