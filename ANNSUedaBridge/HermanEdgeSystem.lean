module

public import ANNSUedaBridge.HermanEdgeIteration

/-! # ANNS III.3.11. Summing the existing geometric series with two separated sources. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem Edges.responses (u : 0 < A) (a : Edges A d M F) (b : Edges A d M G) (m : M ≤ 1/8) :
    ∃ P Q R : ℕ → ℂ → ℂ, (∀ n, Response A (charges M n) (P n) (Q n) (R n)) ∧
      P 0 = F ∧ ∀ n, P (n+1) = F*Q n + -(G*P n) := by
  let E (n : ℕ) := {p : ℂ → ℂ // Edges A d (charges M n) p}
  have ht : ∀ (n : ℕ) (p : E n), ∃ q r : ℂ → ℂ, BoundedWaves A (3*charges M n) q ∧
      Response A (charges M n) p.val q r := fun _ p => p.property.solve u
  choose q r hq hr using ht
  let step (n : ℕ) (p : E n) : E (n+1) :=
    ⟨_,a.charge b m p.property (hq n p)⟩
  let p : (n : ℕ) → E n := Nat.rec (motive := E)
    (⟨F,by simpa [charges] using a⟩ : E 0) step
  exact ⟨fun n => (p n).val,fun n => q n (p n),fun n => r n (p n),
    fun n => hr n (p n),rfl,fun _ => rfl⟩

theorem Edges.system (u : 0 < A) (a : Edges A d M F) (b : Edges A d M G) (m : M ≤ 1/8) :
    ∃ P Q H : ℂ → ℂ, Response A (2*M) P Q H ∧
      ∀ z, (1+G z)*P z = F z * (1 + Q z) := by
  obtain ⟨P,Q,R,hp,h0,h⟩ := Edges.responses u a b m
  have w := Response.sum (charges_sum M).summable hp
  rw [(charges_sum M).tsum_eq] at w
  exact ⟨_,_,_,w,response_identity hp h0 h⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
