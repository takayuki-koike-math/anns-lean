module

public import Oka.AnalyticDimensionPure
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-! The dimension drops at every point of every proper analytic subset of an irreducible analytic set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}

open scoped ENat
open AnalyticSets

theorem regular_of_annihilator {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (h : ∀ t : R, (∀ s ∈ I, t * s = 0) → t = 0) :
    ∃ s ∈ I, s ∈ nonZeroDivisors R := by
  by_contra! c
  have l := Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors (I := I)
    (Set.disjoint_left.mpr fun _ u v => c _ u v)
  apply l.not_ge
  intro r hr
  exact h r fun s hs => congrArg Subtype.val ((Module.mem_annihilator.mp hr) ⟨s,hs⟩)

theorem annihilator {s : baseStalk A p} (hF : AnalyticSubset A F) (e : closure (E \ F) = E)
    (k : ∀ t ∈ vanishing A F p, s * t ∈ vanishing A E p) : s ∈ vanishing A E p := by
  obtain ⟨f,hf⟩ := represents s
  obtain ⟨U,hp,n,g,hg⟩ := hF p
  have w (i) : germ A.R hp (g i) ∈ vanishing A F p := by
    apply (vanishes_iff (from_section hp (g i))).mpr
    filter_upwards [U.isOpen.eventually_mem hp] with z hz t
    rw [sectionFn_apply _ hz]
    exact (hg ⟨z,hz⟩).mp t i
  have u : ∀ᶠ z in 𝓝 p, z ∈ E \ F → f z = 0 := by
    filter_upwards [U.isOpen.eventually_mem hp,eventually_all.mpr fun i =>
      (vanishes_iff (hf.mul (from_section hp (g i)))).mp (k _ (w i))] with z hz h t
    obtain ⟨i,l⟩ := not_forall.mp (mt (hg ⟨z,hz⟩).mpr t.2)
    have a := h i t.1
    rw [Pi.mul_apply,sectionFn_apply _ hz] at a
    exact (mul_eq_zero.mp a).resolve_right l
  apply (vanishes_iff hf).mpr
  filter_upwards [hf.hol.near,u.eventually_nhds] with z hz h m
  by_contra l
  apply mem_closure_iff_frequently.mp (show z ∈ closure (E \ F) from e.symm ▸ m)
  filter_upwards [h,hz.continuousAt.eventually_ne l] with y hy hy' t using hy' (hy t)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem drop (a : Atlas A) (h : AnalyticSubset A E) (r : Irreducible A E)
    (hF : AnalyticSubset A F) (i : F ⊂ E) (p : X) :
    localDim A F p + 1 ≤ localDim A E p := by
  let _ : IsNoetherianRing (baseStalk A p) := StalkRing.noetherian A.trivialThickening a p
  have k : vanishing A E p ≤ vanishing A F p := vanishing_mono (Eventually.of_forall fun _ h => i.1 h)
  let u := Ideal.Quotient.factor k
  have t (s : germRing A E p) (j : ∀ w ∈ RingHom.ker u, s * w = 0) : s = 0 := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective s
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply annihilator hF (r.dense a h hF i.2)
    intro c hc
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul]
    exact j _ (show u (Ideal.Quotient.mk _ c) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hc)
  obtain ⟨s,z,w⟩ := regular_of_annihilator (RingHom.ker u) t
  exact ringKrullDim_succ_le_of_surjective u (Ideal.Quotient.factor_surjective k) w z
end Oka.Grauert.AnalyticDimension
