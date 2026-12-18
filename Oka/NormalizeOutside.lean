module

public import Oka.NormalizeIdempotent
public import Oka.FibreAnalytic

/-! Transport an analytic exceptional set and its dense complement into an ambient model. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {E : Set X} {C : ℝ}

/-- The part of the local model lying over the complement of the exceptional set. -/
def outside (Z : Set V) (v : V → X) (E : Set X) : Set V :=
  {z | z ∈ Z ∧ v z ∉ E}

variable (m : Model A Z u v p)
include m

theorem Model.outside_analytic (h : AnalyticSubset A E) :
    AnalyticSetAt (Z \ outside Z v E) (u p) := by
  obtain ⟨U,hp,n,s,e⟩ := h p
  choose g hg eg using fun i => m.regular_iff.mp (sectionFn_hol (A := A) (s i) hp)
  apply Third.analytic_congr (m.atPoint.analytic.cuts g hg)
  filter_upwards [eventually_all.mpr eg,eventually_nhdsWithin_iff.mp
    (m.atPoint.back.eventually (U.isOpen.eventually_mem hp))] with z hz hu
  by_cases k : z ∈ Z
  · have i := hu k
    have e' (j : Fin n) : g j z = A.ev ⟨v z,i⟩ (s j) :=
      (hz j k).trans (sectionFn_apply _ i)
    simp only [outside,Set.mem_ofPred_eq,Set.mem_sdiff,k,true_and,not_not,e']
    exact (e ⟨v z,i⟩).symm
  · simp [k]

theorem Model.outside_dense (h : Dense Eᶜ) :
    Third.DenseAlong (outside Z v E) Z (u p) := by
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [m.atPoint.back.eventually m.near,m.atPoint.right] with z n e
  have r := n.atPoint.cont.tendsto
  rw [e] at r
  apply r.frequently
  apply ((mem_closure_iff_frequently.mp (h (v z))).and_eventually n).mono
  intro y hy
  exact ⟨hy.2.mem,by rw [hy.2.left]; exact hy.1⟩
end Oka.Grauert.Normalize
