module

public import ANNS.ChapterIII.KodairaPolePatch
public import ANNS.ChapterIII.KodairaUniformExponent

/-! # ANNS III.2.136. Extension by zero and a centered local model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

namespace PolePatch

variable (P : PolePatch A n) {α : ℝ} {p y : X} {t : ℂ}


def weight (α : ℝ) (p : X) (t : ℂ) (y : X) :=
  P.χ y ^ 2 * (α * logarithm (P.d p) t (P.d y))

theorem on_chart (hy : y ∈ P.d.source) (α : ℝ) (p : X) (t : ℂ) :
    P.weight α p t ∘ P.d.symm =ᶠ[𝓝 (P.d y)] dampedLog (P.χ ∘ P.d.symm) α (P.d p) t := by
  filter_upwards [P.d.open_target.eventually_mem (P.d.map_source hy)] with z hz
  simp only [Function.comp_apply,weight,dampedLog,P.d.right_inv hz]

theorem cutoff_chart (hy : y ∈ P.d.source) :
    ContDiffAt ℝ ∞ (P.χ ∘ P.d.symm) (P.d y) :=
  (realC_iff P.chart hy).mp (P.smooth _ trivial)

theorem off (hy : y ∉ tsupport P.χ) (α : ℝ) (p : X) (t : ℂ) :
    P.weight α p t =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
  simp [weight,show P.χ z = 0 from hz]

theorem regular (hp : p ∈ P.K) (h : t ≠ 0 ∨ y ≠ p) (α : ℝ) :
    A.RealCAt ∞ (P.weight α p t) y := by
  by_cases hy : y ∈ tsupport P.χ
  · have he := P.inside hy
    have hn : t ≠ 0 ∨ P.d y ≠ P.d p :=
      h.imp_right fun hn eq => hn (P.d.injOn he (P.center_in hp) eq)
    exact (realC_iff P.chart he).mpr
      ((damped_at hn (P.cutoff_chart he) α).congr_of_eventuallyEq (P.on_chart he α p t))
  unfold RealCAt RealCIn
  exact contDiffAt_const.congr_of_eventuallyEq
    ((P.off hy α p t).comp_tendsto ((A.chart y).e.tendsto_symm (A.mem y)))

theorem smooth_weight (hp : p ∈ P.K) (ht : t ≠ 0) (α : ℝ) :
    A.RealCOn ∞ (P.weight α p t) univ :=
  fun _ _ => P.regular hp (Or.inl ht) α

theorem local_model (Q : PolePatch A (n+1)) {p : X} (hp : p ∈ Q.K) (j : ℕ) :
    ∃ c : Center A p n, LogPole c j (Q.weight ((n+1 : ℕ) + (j : ℝ)) p 0) := by
  let c := Center.ofChart ⟨n+1,Q.d⟩ rfl Q.chart (Q.center_in hp)
  refine ⟨c,fun _ => 0,continuousAt_const,?_⟩
  filter_upwards [Q.opened.eventually_mem (Q.within hp)] with y hy
  rw [weight,Q.plateau y hy,one_pow,one_mul,logarithm,norm_zero,zero_pow (by decide),zero_add,add_zero]
  rfl
end PolePatch

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
