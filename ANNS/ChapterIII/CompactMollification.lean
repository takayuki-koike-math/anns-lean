module

public import ANNS.ChapterIII.EuclideanPotentials
public import ANNS.ChapterIII.KernelMonotone

/-! # ANNS §2.10. Smooth plurisubharmonic approximation on an arbitrary compact subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Smoothing

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Mollifier ANNS
variable {U V K : Set (H n)} {x : H n} {r c d b : ℝ} {f g : H n → ℝ}

/-- Dini's argument on a compact subset of the domain of a convolution.
    One and the same smoothing radius works at all its points. -/
theorem compact_approximation (p : Psh Ω (Plane.ofReal v)) (a : ContinuousOn v Ω)
    (o : IsOpen V) (m : V ⊆ K) (k : IsCompact K) (i : K ⊆ Ω)
    (h : IsCompact U) (d : U ⊆ V) {ε : ℝ} (e : 0 < ε) :
    ∃ g : H n → ℝ, ContDiffOn ℝ ∞ g V ∧ Psh V (Plane.ofReal g) ∧
      (∀ x ∈ V, v x ≤ g x) ∧ ∀ x ∈ U, g x < v x + ε := by
  obtain ⟨r,t,j⟩ := k.exists_cthickening_subset_open Ω.isOpen i
  have b : Room V r (cthickening r K) := fun _ l => closedBall_subset_cthickening (m l) r
  let G := approx r (Plane.ofReal v)
  have s := approx_smooth (p.mono j) o k.cthickening b t
  have w : ∀ x ∈ V, closedBall x r ⊆ Ω := fun _ l => (b _ l).trans j
  let D (n : ℕ) := V ∩ {x | G n x < v x + ε}
  have l (n : ℕ) : IsOpen (D n) := by
    have q : ContinuousOn (fun x => G n x - (v x + ε)) V :=
      (s n).1.continuousOn.sub ((a.mono (m.trans i)).add continuousOn_const)
    simpa only [D,Set.preimage,Set.mem_Iio,sub_neg] using
      q.isOpen_inter_preimage o (isOpen_Iio (a := 0))
  have u : U ⊆ ⋃ n, D n := by
    intro x hx
    have z : (⨅ n, Plane.ofReal (G n) x) < ((v x + ε : ℝ) : WithBot ℝ) := by
      rw [show (⨅ n, Plane.ofReal (G n) x) = Plane.ofReal v x from approx_inf p (w x (d hx)) t]
      exact WithBot.coe_lt_coe.mpr (lt_add_of_pos_right _ e)
    obtain ⟨n,hn⟩ := (ciInf_lt_iff (OrderBot.bddBelow _)).mp z
    exact mem_iUnion.mpr ⟨n,d hx,WithBot.coe_lt_coe.mp hn⟩
  have y : Monotone D := by
    intro n m h x hx
    exact ⟨hx.1,(approx_decreasing p (w x hx.1) t h).trans_lt hx.2⟩
  obtain ⟨N,bN⟩ := h.elim_directed_cover D l u y.directed_le
  refine ⟨G N,(s N).1,(s N).2,fun x hx => ?_,fun x hx => (bN hx).2⟩
  exact WithBot.coe_le_coe.mp ((approx_inf p (w x hx) t).symm.le.trans
    (ciInf_le (OrderBot.bddBelow _) N))

end ANNS.ChapterIII.Cartan.Smoothing

