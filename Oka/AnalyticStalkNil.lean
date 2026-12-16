module

public import Oka.AnalyticStalkRows
public import Oka.NilpotentNoetherian

/-! The kernel of reduction on the actual ring stalk is finitely generated and has a uniform nilpotence exponent for its elements. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)


theorem repr_kernel {x : stalk S p} (hx : x ∈ RingHom.ker (reduce D p)) (h : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (t : Coeff S V),
      D.map V t = 0 ∧ germ S hv t = x := by
  obtain ⟨W,i,hw,s,rfl⟩ := repr x h
  change reduce D p (germ S hw s) = 0 at hx
  rw [reduce_germ] at hx
  obtain ⟨V,hv,j,e⟩ := vanishes hx
  exact ⟨V,j.trans i,hv,ρ S j s,(D.map_res j s).trans e,restrict S j hv s⟩

theorem kernel_fg (p : Y) : (RingHom.ker (reduce D p)).FG := by
  obtain ⟨U,h,I,fI,a,ha,hs⟩ := D.finite p
  refine fg_of_sum _ (fun i => germ S h (a i)) ?_ ?_
  · intro i
    change reduce D p (germ S h (a i)) = 0
    rw [reduce_germ]
    exact (congrArg (germ B.R h) (ha i)).trans (map_zero _)
  intro x hx
  obtain ⟨V,i,hv,t,ht,rfl⟩ := repr_kernel D hx h
  obtain ⟨W,k,hw,c,hc⟩ := hs i t ht p hv
  have e := congrArg (germ S hw) hc
  simp only [map_sum,map_mul,restrict] at e
  exact ⟨fun i => germ S hw (c i),e⟩

theorem kills_power {n : ℕ} {a : Coeff S U} (h : Kills D.π n a) {t : Coeff S U}
    (ht : D.map U t = 0) : a * t^n = 0 := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,mul_one]
    exact h
  | succ n ih =>
    have e := h U le_rfl t ht
    rw [Transfer.ρ_id] at e
    rw [pow_succ',← mul_assoc]
    exact ih e

theorem kernel_power (p : Y) : ∃ n : ℕ, ∀ x ∈ RingHom.ker (reduce D p), x^n = 0 := by
  obtain ⟨U,h,n,hn⟩ := D.nil p
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨V,i,hv,t,ht,rfl⟩ := repr_kernel D hx h
  have e := kills_power D (D.kills_res hn i) ht
  rw [map_one,one_mul] at e
  rw [← map_pow,e,map_zero]

theorem kernel_nil (p : Y) : ∀ x ∈ RingHom.ker (reduce D p), IsNilpotent x := by
  obtain ⟨n,h⟩ := kernel_power D p
  exact fun x hx => ⟨n,h x hx⟩
end Oka.Grauert.StalkRing
