module

public import Oka.GrauertMatrix

/-! Finite approximation from absolutely summable expansions of the images
of a null sequence of lifts. The coefficient matrix acts on the ℓ¹ space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Summation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {A : Type} [Ring A]
variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
variable {S : Gauge A}
variable {L E : Type} [AddCommGroup L] [AddCommGroup E] [Module A L] [Module A H]
variable [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L]
variable [ContinuousConstSMul A H] {D : Probes H} {Q : Probes L}
variable {b : L →ₗ[A] H} {r : E →+ H} {t x : ℕ → H} {y : ℕ → L}
open Gauge


theorem matrix_approximation (hb : Continuous b)
    (u : Bounded D (mult t) S) (v : Bounded Q (mult y) S)
    (e : ∀ n, b (y n) + x n = t n)
    {m : ℕ → S.Space} (he : ∀ n, u.sum (m n) = x n)
    {c : ℝ} (hc : 0 ≤ c) (h : Uniform m c)
    (N : ℕ) (k : ∀ n ≥ N, ∀ i, ‖(m n).val i‖ ≤ 1/2)
    (covers : ∀ a, ∃ z, u.sum z = r a) :
    ∃ F : Perturbation A b.toAddMonoidHom (fun i : Fin N => x i), ∀ a, ∃ z, F.π z = r a := by
  have l := tail_small k
  let w := h.control hc
  let s := l.control (by norm_num)
  refine ⟨⟨S.Space,inferInstance,inferInstance,inferInstance,inferInstance,
    S.ι,S.Entry,inferInstance,inferInstance,S.rows.subtype,S.emb,u.sum,w.sum,s.sum,?_,?_,
    s.continuous,fun i => ⟨1/2,by norm_num,by norm_num,operator_bound l (by norm_num) i⟩⟩,covers⟩
  · intro z
    refine ⟨v.sum z,?_⟩
    change u.sum z - u.sum (w.sum z) = b (v.sum z)
    apply HasSum.unique ((u.computes z).sub (evaluate h hc u z))
    convert (v.computes z).map b hb using 1
    funext n
    change S.coeff n z • t n - S.coeff n z • u.sum (m n) = b (S.coeff n z • y n)
    rw [map_smul,he,← smul_sub,← e,add_sub_cancel_right]
  · intro z
    refine ⟨fun i => S.coeff i.val z,?_⟩
    change u.sum (w.sum z - s.sum z) = _
    rw [finite_head h hc l u z]
    simp only [he]

/-- A criterion phrased entirely as estimates and expansions. The topology
of sections can depend on the open set, but N is the same on every open. -/
def MatrixBound (b : L →ₗ[A] H) (r : E →+ H)
    (t x : ℕ → H) (y : ℕ → L) (N : ℕ) : Prop :=
  ∃ (S : Gauge A) (D : Probes H) (Q : Probes L),
    Continuous b ∧ Bounded D (mult t) S ∧ Bounded Q (mult y) S ∧
    (∀ a, ∃ z : ℕ → A, S.Normal z ∧ HasSum (fun j => z j • t j) (r a)) ∧
    ∃ (m : ℕ → ℕ → A) (c : ℝ), 0 ≤ c ∧ (∀ n, S.Normal (m n)) ∧
      (∀ n, HasSum (fun j => m n j • t j) (x n)) ∧
      (∀ n i, (∑' j, ‖S.j (m n j) i‖) ≤ c) ∧
      ∀ n ≥ N, ∀ i, (∑' j, ‖S.j (m n j) i‖) ≤ 1/2

omit [ContinuousConstSMul A H] in
theorem evaluate_make (u : Bounded D (mult t) S) {z : ℕ → A} (hz : S.Normal z)
    {a : H} (ha : HasSum (fun n => z n • t n) a) :
    u.sum (S.make z hz) = a := by
  apply HasSum.unique (u.computes _)
  simpa only [coeff_make] using (show HasSum (fun n => mult t n (z n)) a from ha)

theorem MatrixBound.approx {N : ℕ} (h : MatrixBound b r t x y N)
    (e : ∀ n, b (y n) + x n = t n) :
    ∃ F : Perturbation A b.toAddMonoidHom (fun i : Fin N => x i), ∀ a, ∃ z, F.π z = r a := by
  obtain ⟨S,D,Q,hb,u,v,cover,m,c,hc,hm,he,hu,hk⟩ := h
  let M (n : ℕ) := S.make (m n) (hm n)
  have ht (n : ℕ) (i : S.ι) : ‖(M n).val i‖ = ∑' j, ‖S.j (m n j) i‖ := by
    simpa only [M,coeff_make] using (S.total (M n) i).tsum_eq.symm
  refine matrix_approximation hb u v e (m := M) (fun n => evaluate_make u (hm n) (he n)) hc
    (fun n i => (ht n i).trans_le (hu n i)) N (fun n hn i => (ht n i).trans_le (hk n hn i)) ?_
  intro a
  obtain ⟨z,hz,he⟩ := cover a
  exact ⟨_,evaluate_make u hz he⟩

end Oka.Grauert.Summation
