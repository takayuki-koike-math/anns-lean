module

public import Oka.GlobalZerosLine

/-! An entire function with prescribed first nonzero Taylor term at every nonnegative integer. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
open LineSupport

def point (w : ℂ) : Line := ⟨w,trivial⟩

theorem point_cont : Continuous point := continuous_id.subtype_mk _

theorem entire (f : LineSupport.A.Global) (w : ℂ) :
    AnalyticAt ℂ (fun z => LineSupport.A.val f (point z)) w := by
  obtain ⟨g,hg,he⟩ := LineSupport.presentation.localRep (point w) ⊤ trivial f
  exact (show AnalyticAt ℂ g w from hg).congr (((point_cont.tendsto w).eventually he).mono
    fun z h => (h trivial).symm)

theorem taylor_orders (m : ℕ → ℕ) :
    ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧
      ∀ n : ℕ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ↑n ∧ g ↑n = 1 ∧
        ∀ᶠ z in 𝓝 (n : ℂ), F z = (z - n) ^ m n * g z := by
  obtain ⟨f,hf⟩ := orders m
  refine ⟨fun z => LineSupport.A.val f (point z),entire f,fun n => ?_⟩
  obtain ⟨g,hg,e,k⟩ := hf n
  exact ⟨g,hg,e,(point_cont.tendsto n).eventually k⟩
end Oka.Grauert.GlobalZeros
