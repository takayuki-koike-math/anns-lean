module

public import Oka.GrauertNuclear

/-! A nuclear series before shrinking the base. The fixed absolutely summable
majorant and a single seminorm control all smaller test opens. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Summation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A : Type} [Ring A]
open Series
variable {E F B : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup B] [Module A F]
variable {b : B →+ F} {r : E →+ F}
variable {S : Source b r} {t : ℕ → F}
variable {R H L G : Type} [Ring R] [AddCommGroup H] [AddCommGroup L] [AddCommGroup G]
variable [Module R H] [Module R L] [Module R G]
variable {σ : A →+* R} {T : F →+ H} {P : E → G} {u : G →ₗ[R] H} {d : L →ₗ[R] H}
variable {C : B → L}


structure Majorant (A : Type) [Ring A] [Module A F] (S : Source b r) (t : ℕ → F) where
  atom : S.target.null t
  a : S.L → ℕ → A
  expansion :
    let _ := S.target.metric
    ∀ z, HasSum (fun n => a z n • t n) (r (S.p z))
  weight : ℕ → ℝ
  finite : Summable weight
  mass : S.L → ℝ
  small : ∀ w : ℕ → B × S.L, S.domain.null w → Tendsto (fun n => mass (w n).2) atTop (𝓝 0)
  size : A → ℝ
  estimate : ∀ z n, size (a z n) ≤ mass z * weight n

namespace Majorant
variable (M : Majorant A S t)

def bound (z : S.L) := M.mass z * (∑' j, M.weight j)

theorem cutoff (w : ℕ → B × S.L) (hw : S.domain.null w) :
    ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧ (∀ n, M.bound (w n).2 ≤ c) ∧
      ∀ n ≥ N, M.bound (w n).2 ≤ 1/2 := by
  have h : Tendsto (fun n => M.bound (w n).2) atTop (𝓝 0) := by
    simpa [bound] using (M.small w hw).mul_const (∑' j, M.weight j)
  obtain ⟨c,hc⟩ := h.bddAbove_range
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  exact ⟨N,max c 0,le_max_right _ _,fun n => (hc (mem_range_self n)).trans
    (le_max_left _ _),fun n hn => (hN n hn).le⟩

/-- All hypotheses on a smaller open, including ordinary change of base
for the source. The generators for this change of base may be infinite. -/
structure Change (σ : A →+* R) (T : F →+ H) (P : E → G) (C : B → L)
    (d : L →ₗ[R] H) (u : G →ₗ[R] H) where
  gauge : Gauge R
  target : TopologicalSpace H
  add : IsTopologicalAddGroup H
  haus : T2Space H
  act : ContinuousConstSMul R H
  probes : Probes H
  source : TopologicalSpace L
  addL : IsTopologicalAddGroup L
  hausL : T2Space L
  probesL : Probes L
  bd : Continuous d
  restrict :
    let _ := S.target.metric
    Continuous T
  linear : ∀ a x, T (a • x) = σ a • T x
  comm : ∀ x, T (r x) = u (P x)
  scaled : ∀ i a, ‖gauge.j (σ a) i‖ ≤ M.size a
  bounded : Bounded probes (Gauge.mult (fun n => T (t n))) gauge
  lifts : ∀ w : ℕ → B × S.L, S.domain.null w →
    Bounded probesL (Gauge.mult (fun n => C (w n).1)) gauge
  basechange : ∀ z, ∃ (v : ℕ → S.L) (a : ℕ → R) (c : ℝ),
    0 ≤ c ∧ (∀ n, M.bound (v n) ≤ c) ∧ gauge.Normal a ∧
    HasSum (fun n => a n • u (P (S.p (v n)))) (u z)

namespace Change
variable {M} (D : M.Change σ T P C d u)

theorem normal (z : S.L) : D.gauge.Normal (fun j => σ (M.a z j)) :=
  fun i => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => (D.scaled i _).trans (M.estimate z j)) (M.finite.mul_left (M.mass z))

def row (z : S.L) := D.gauge.make _ (D.normal z)

theorem le (z : S.L) (i : D.gauge.ι) :
    ‖(D.row z).val i‖ ≤ M.bound z := by
  apply hasSum_le _ (D.gauge.total _ _) (M.finite.hasSum.mul_left _)
  intro j
  simp only [row,Gauge.coeff_make]
  exact (D.scaled i _).trans (M.estimate z j)

def eval : D.gauge.Space →+ H :=
  let _ := D.target
  let _ := D.add
  let _ := D.haus
  D.bounded.sum

theorem evaluates (z : S.L) : D.eval (D.row z) = u (P (S.p z)) := by
  let _ := D.target
  let _ := D.add
  let _ := D.haus
  let _ := S.target.metric
  apply evaluate_make D.bounded (D.normal z)
  simpa only [Function.comp_def,D.linear,D.comm] using (M.expansion z).map T D.restrict

theorem reaches (z : G) : ∃ x, D.eval x = u z := by
  let _ := D.target
  let _ := D.add
  let _ := D.haus
  let _ := D.act
  obtain ⟨v,a,c,hc,hm,ha,he⟩ := D.basechange z
  let m (n : ℕ) := D.row (v n)
  have k : Gauge.Uniform m c := fun n i => (D.le _ i).trans (hm n)
  let y := D.gauge.make a ha
  refine ⟨(k.control hc).sum y,HasSum.unique (Gauge.evaluate k hc D.bounded y) ?_⟩
  change HasSum (fun n => D.gauge.coeff n y • D.eval (m n)) (u z)
  simpa only [y,m,Gauge.coeff_make,D.evaluates] using he

include D in
theorem approximate (w : ℕ → B × S.L) (hw : S.domain.null w)
    (e : ∀ n, d (C (w n).1) + T (r (S.p (w n).2)) = T (t n))
    {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n, M.bound (w n).2 ≤ c)
    (k : ∀ n ≥ N, M.bound (w n).2 ≤ 1/2) :
    ∃ J : Perturbation R d.toAddMonoidHom (fun n : Fin N => T (r (S.p (w n).2))),
      ∀ a, ∃ z, J.π z = u a := by
  let _ := D.target
  let _ := D.add
  let _ := D.haus
  let _ := D.act
  let _ := D.source
  let _ := D.addL
  let _ := D.hausL
  exact matrix_approximation (r := u.toAddMonoidHom) D.bd D.bounded (D.lifts w hw) e
    (fun n => (D.evaluates (w n).2).trans (D.comm _).symm) hc
    (fun n i => (D.le _ i).trans (h n)) N (fun n hn i => (D.le _ i).trans (k n hn)) D.reaches

end Change
end Majorant

end Oka.Grauert.Summation
