module

public import Oka.NullThick
public import Oka.LocalEquations

/-! Stalk membership and explicit linear combinations on an open neighbourhood, including the nonreduced structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)

variable (hp : p ∈ U) (f : J → Coeff S U) (g : Coeff S U)

theorem combination :
    germ S hp g ∈ generated f hp ↔
      ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ c : J → Coeff S V,
        ρ S i g = ∑ j, c j * ρ S i (f j) := by
  rw [generated,Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨V,i,hv,t,ht⟩ := Locality.represent_family c hp
    have he : germ S hv (ρ S i g) = germ S hv (∑ j, t j * ρ S i (f j)) := by
      simp only [map_sum,map_mul,StalkRing.restrict,ht,hc]
    obtain ⟨W,hw,k,j,h⟩ := common he
    refine ⟨W,k.trans i,hw,fun a => ρ S j (t a),?_⟩
    simpa only [map_sum,map_mul,Transfer.rr] using h
  rintro ⟨V,i,hv,c,e⟩
  refine ⟨fun j => germ S hv (c j),?_⟩
  simpa only [map_sum,map_mul,StalkRing.restrict] using congrArg (germ S hv) e.symm

theorem power :
    let _ := StalkRing.ring D p
    germ S hp g ∈ (generated f hp).radical ↔
      ∃ (n : ℕ) (_ : 0 < n) (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ c : J → Coeff S V,
        (ρ S i g)^n = ∑ j, c j * ρ S i (f j) := by
  let _ := StalkRing.ring D p
  dsimp only
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n,h⟩
    have t : germ S hp (g^(n+1)) ∈ generated f hp := by
      rw [map_pow,pow_succ]
      exact (generated f hp).mul_mem_right _ h
    obtain ⟨V,i,hv,c,hc⟩ := (combination hp f _).mp t
    rw [map_pow] at hc
    exact ⟨n+1,Nat.succ_pos _,V,i,hv,c,hc⟩
  rintro ⟨n,_,V,i,hv,c,hc⟩
  refine ⟨n,?_⟩
  rw [← map_pow]
  exact (combination hp f _).mpr ⟨V,i,hv,c,by rw [map_pow,hc]⟩
end Oka.Grauert.Nullstellensatz
