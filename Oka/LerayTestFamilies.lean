module

public import Oka.DiscreteBoundary
public import Oka.ConvexDiscrete

/-! Linear extension by zero, and independent obstructions indexed by an infinite subset of a holomorphic hull. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution
variable {I J : Type}

def insert (e : I → J) : (I → ℂ) →ₗ[ℂ] (J → ℂ) :=
  LinearMap.pi (fun j => if h : ∃ i, e i = j then LinearMap.proj h.choose else 0)

theorem insert_at {e : I → J} (he : Function.Injective e) (v : I → ℂ) (i : I) :
    insert e v (e i) = v i := by
  have h : ∃ k, e k = e i := ⟨i,rfl⟩
  change (if e' : ∃ k, e k = e i then LinearMap.proj e'.choose else
    (0 : (I → ℂ) →ₗ[ℂ] ℂ)) v = _
  rw [dite_eq_left h]
  exact congrArg v (he h.choose_spec)

theorem insert_off {e : I → J} (v : I → ℂ) {j : J} (h : j ∉ range e) :
    insert e v j = 0 := by
  change (if e' : ∃ k, e k = j then LinearMap.proj e'.choose else
    (0 : (I → ℂ) →ₗ[ℂ] ℂ)) v = _
  change ¬∃ k, e k = j at h
  rw [dite_eq_right h]
  rfl

theorem infinite_test [Infinite I] {L : Type} [AddCommGroup L] [Module ℂ L]
    (u : (I → ℂ) →ₗ[ℂ] L) (h : Function.Injective u) : ¬FiniteDimensional ℂ L := by
  intro hd
  let k := Module.finrank ℂ L
  let e : Fin (k+1) → I := Infinite.natEmbedding I ∘ Fin.val
  have hi : Function.Injective e := (Infinite.natEmbedding I).injective.comp Fin.val_injective
  have hm : Function.Injective (insert e) := by
    intro v w eq
    exact funext fun i => (insert_at hi v i).symm.trans ((congrFun eq _).trans (insert_at hi w i))
  have hc := LinearMap.finrank_le_finrank_of_injective
    (f := u.comp (insert e)) (h.comp hm)
  rw [Module.finrank_pi,Fintype.card_fin] at hc
  exact (Nat.lt_irrefl k) hc

def growth : (ℕ → ℂ) →ₗ[ℂ] (ℕ × ℕ → ℂ) :=
  LinearMap.pi (fun z => (z.2 : ℂ) • LinearMap.proj z.1)

theorem growth_zero (v : ℕ → ℂ) (r : ℝ) (h : ∀ z, ‖growth v z‖ ≤ r) : v = 0 := by
  funext i
  by_contra hn
  have hv : 0 < ‖v i‖ := norm_pos_iff.mpr hn
  obtain ⟨m,hm⟩ := exists_nat_gt (r / ‖v i‖)
  have he : ‖(m : ℂ) * v i‖ ≤ r := h (i,m)
  rw [norm_mul,Complex.norm_natCast] at he
  exact (not_le.mpr ((div_lt_iff₀ hv).mp hm)) he
end Oka.Grauert.Leray
