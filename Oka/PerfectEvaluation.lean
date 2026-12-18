module

public import Oka.PerfectTransport
public import Oka.AnalyticRankLocus

/-! Comparing matrices before and after passage to the residue field. Each scalar in the field has a specified constant lift. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R k : Type} [CommRing R] [Field k] {I J K : Type}
variable {c : k →+* R} {ε : R →+* k}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable {a : (I → k) →ₗ[k] (J → k)} {b : (J → k) →ₗ[k] (K → k)}

def Evaluates (ε : R →+* k) (A : (I → R) →ₗ[R] (J → R))
    (a : (I → k) →ₗ[k] (J → k)) : Prop :=
  ∀ v, a (sendRow ε v) = sendRow ε (A v)

theorem evaluate_constant (h : ε.comp c = RingHom.id k) (v : I → k) :
    sendRow ε (sendRow c v) = v := funext fun i => DFunLike.congr_fun h (v i)

theorem residue_zero {v : I → R} :
    Inside (RingHom.ker ε) v ↔ sendRow ε v = 0 :=
  ⟨fun e => funext fun i => e i,fun e i => congrFun e i⟩

theorem residue_eq {u v : I → R} :
    Inside (RingHom.ker ε) (u - v) ↔ sendRow ε u = sendRow ε v := by
  rw [residue_zero,send_sub,sub_eq_zero]

theorem Evaluates.ker (u : Evaluates ε B b) (v : J → R) :
    Inside (RingHom.ker ε) (B v) ↔ sendRow ε v ∈ LinearMap.ker b := by
  rw [residue_zero,LinearMap.mem_ker,u]

theorem Evaluates.complex (h : ε.comp c = RingHom.id k) (u : Evaluates ε A a)
    (w : Evaluates ε B b) (sq : ∀ x, B (A x) = 0) (v : I → k) :
    b (a v) = 0 := by
  rw [← evaluate_constant h v,u,w,sq,send_zero]

theorem Evaluates.range (h : ε.comp c = RingHom.id k) (u : Evaluates ε A a)
    (v : J → R) :
    (∃ w, Inside (RingHom.ker ε) (v - A w)) ↔ sendRow ε v ∈ LinearMap.range a := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨sendRow ε w,(u w).trans (residue_eq.mp hw).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨sendRow c y,residue_eq.mpr (by rw [← u,evaluate_constant h,hy])⟩
end Oka.Grauert.Perfect
