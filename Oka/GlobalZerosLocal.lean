module

public import Oka.GlobalZerosEscaping
public import Oka.SharpStalkRadical

/-! Reducedness of the local ring and the existence of a nonzero vanishing germ at any nonisolated point of a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}

theorem reduced_pow {x : stalk B.R p} {n : ℕ} (h : x ^ n = 0) : x = 0 := by
  obtain ⟨U,_,hu,a,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [← map_pow] at h
  obtain ⟨V,hv,i,e⟩ := StalkRing.vanishes h
  have ha : ρ B.R i a = 0 := by
    apply B.ext
    intro y
    rw [map_zero]
    apply eq_zero_of_pow_eq_zero (n := n)
    rw [← map_pow,← map_pow,e,map_zero]
  rw [← StalkRing.restrict B.R i hv,ha,map_zero]

theorem scalar_value (b : Atlas B) (p : Y) (z : ℂ) :
    StalkRing.eval (unthick B) p (global B.R p (b.scalars z)) = z :=
  (eval_global (unthick B) p _).trans (b.ev_scalars z _)

theorem equal_near {s t : B.Global} (h : global B.R p s = global B.R p t) :
    B.val s =ᶠ[𝓝 p] B.val t := by
  obtain ⟨V,hv,i,j,e⟩ := common h
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  have k := congrArg (B.ev (⟨y,hy⟩ : V)) e
  rw [B.res,B.res] at k
  exact k

theorem nonzero (b : Atlas B) (H : IsStein B) (hp : p ∈ limitPoints Y) :
    ∃ x ∈ maximal (unthick B) p, x ≠ 0 := by
  by_contra! he
  obtain ⟨I,fi,s,U,hu,c⟩ := H.coordinates p
  have n (i : I) : ∀ᶠ x in 𝓝 p, B.val (s i) x = B.val (s i) p := by
    have e : global B.R p (s i) - global B.R p (b.scalars (B.val (s i) p)) ∈
        maximal (unthick B) p := by
      rw [mem_maximal,map_sub,sub_eq_zero,scalar_value,eval_global]
      rfl
    filter_upwards [equal_near (sub_eq_zero.mp (he _ e))] with y hy
    exact hy.trans (b.ev_scalars _ _)
  apply hp
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have : y = p := hy
  subst y
  filter_upwards [U.isOpen.mem_nhds hu,(eventually_all.mpr n)] with y hy e
  exact c.inj hy hu (funext e)
end Oka.Grauert.GlobalZeros
