module

public import Oka.AnalyticDimensionBound

/-! Controlling the dimension of an analytic subset one component at a time. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}

open scoped ENat

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem Bounded.weaken (b : Bounded A E n) (i : n ≤ d) : Bounded A E d :=
  fun x hx => (b x hx).trans (Nat.cast_le.mpr i)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem singleton_bound (a : Atlas A) (l : E.Subsingleton) : Bounded A E n := by
  intro p hp
  rw [l.eq_singleton_of_mem hp, localDim_singleton a]
  exact Nat.cast_nonneg _

theorem proper_bound (a : Atlas A) (h : AnalyticSubset A E) (r : Irreducible A E)
    (b : Bounded A E (d+1)) (g : AnalyticSubset A F) (i : F ⊂ E) : Bounded A F d := by
  intro p hp
  obtain ⟨n,e⟩ := localDim_finite a hp
  have l := (drop a h r g i p).trans (b p (i.1 hp))
  rw [e,←Nat.cast_one (R := WithBot ℕ∞),← Nat.cast_add] at l
  rw [e]
  exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp l))

theorem zero_irreducible (a : Atlas A) (h : AnalyticSubset A E) (r : Irreducible A E)
    (b : Bounded A E 0) : E.Subsingleton := by
  obtain ⟨p,hp⟩ := r.1
  suffices E ⊆ {p} from (Set.subsingleton_singleton).anti this
  by_contra c
  have t := (drop a h r (a.analytic_finite (Set.finite_singleton p))
    ⟨singleton_subset_iff.mpr hp,c⟩ p).trans (b p hp)
  rw [localDim_singleton a,zero_add,Nat.cast_zero] at t
  exact not_le_of_gt zero_lt_one t

theorem cut (a : Atlas A) (h : AnalyticSubset A E) (b : Bounded A E (d+1))
    (g : AnalyticSubset A F) (i : F ⊆ E)
    (l : ∀ Z ∈ components A E, Z ⊆ F → Bounded A Z d) : Bounded A F d := by
  apply (bounded_iff a g).mpr
  intro T k
  obtain ⟨Z,u,v⟩ := bigger a h (parts_mono i k.1)
  by_cases z : Z ⊆ T
  · exact (l Z u (z.trans k.1.2.2)).subset v
  · exact proper_bound a u.1.1 u.1.2.1 (b.subset u.1.2.2) k.1.1 ⟨v,z⟩

theorem cut_bound (a : Atlas A) (h : AnalyticSubset A E) (b : Bounded A E (d+1))
    (g : AnalyticSubset A F) (i : F ⊆ E)
    (l : ∀ Z ∈ components A E, Z ⊆ F → Z.Subsingleton) : Bounded A F d :=
  cut a h b g i fun Z u t => singleton_bound a (l Z u t)
end Oka.Grauert.AnalyticDimension
