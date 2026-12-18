module

public import Oka.AnalyticDimensionDrop
public import Oka.AnalyticSetsDense
public import Mathlib.RingTheory.KrullDimension.Field

/-! Bounds for the dimension of arbitrary unions of locally finite analytic components. -/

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
variable {d n : ℕ}

open scoped ENat

def Bounded (A : Functions X) (E : Set X) (n : ℕ) : Prop := ∀ x ∈ E, localDim A E x ≤ n

theorem Bounded.subset (h : Bounded A E n) (i : F ⊆ E) : Bounded A F n :=
  fun x hx => (localDim_mono A (Eventually.of_forall fun _ t => i t)).trans (h x (i hx))

theorem localDim_singleton (a : Atlas A) (p : X) : localDim A {p} p = 0 := by
  let f := StalkRing.eval A.trivialThickening p
  have k : vanishing A {p} p = RingHom.ker f := by
    ext s
    obtain ⟨g,hg⟩ := represents s
    rw [vanishes_iff hg,RingHom.mem_ker,show f s = g p from hg.eval]
    refine ⟨fun h => h.self_of_nhds rfl,fun e => Eventually.of_forall ?_⟩
    rintro z (rfl : z = p)
    exact e
  have t : Function.Surjective f := fun z => ⟨_,(rep_const a z).eval⟩
  exact (ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq k).trans
    (RingHom.quotientKerEquivOfSurjective t))).trans (ringKrullDim_eq_zero_of_field ℂ)

theorem vanishing_union (A : Functions X) (E F : Set X) (p : X) :
    vanishing A (E ∪ F) p = vanishing A E p ⊓ vanishing A F p := by
  refine le_antisymm (le_inf (vanishing_mono (Eventually.of_forall fun _ => Or.inl))
    (vanishing_mono (Eventually.of_forall fun _ => Or.inr))) ?_
  intro s h
  obtain ⟨f,hf⟩ := represents s
  apply (vanishes_iff hf).mpr
  filter_upwards [(vanishes_iff hf).mp h.1,(vanishes_iff hf).mp h.2] with x u v hx
  exact hx.elim u v

theorem localDim_union (A : Functions X) (E F : Set X) (p : X) :
    localDim A (E ∪ F) p = max (localDim A E p) (localDim A F p) :=
  (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (vanishing_union A E F p))).trans
    (quotient_inf _ _)

theorem finite_bound_union (a : Atlas A) {G : Set (Set X)} (k : G.Finite)
    (h : ∀ E ∈ G, IsClosed E ∧ Bounded A E n) (p : X) :
    localDim A (⋃₀ G) p ≤ n := by
  have small (F : Set X) (u : IsClosed F) (v : Bounded A F n) : localDim A F p ≤ n := by
    by_cases t : p ∈ F
    · exact v p t
    refine (localDim_mono A (F := {p}) ?_).trans ?_
    · filter_upwards [u.isOpen_compl.eventually_mem t] with z hz l using (hz l).elim
    · rw [localDim_singleton a]
      exact Nat.cast_nonneg _
  induction G, k using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty]
    exact small ∅ isClosed_empty (fun _ t => t.elim)
  | @insert F G _ _ ih =>
    rw [sUnion_insert, localDim_union]
    exact max_le (small _ (h F (mem_insert _ _)).1 (h F (mem_insert _ _)).2)
      (ih fun Z z => h Z (mem_insert_of_mem _ z))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem bounded_iff (a : Atlas A) (h : AnalyticSubset A E) :
    Bounded A E n ↔ ∀ F ∈ components A E, Bounded A F n := by
  refine ⟨fun b _ u => b.subset u.1.2.2,fun b p _ => ?_⟩
  obtain ⟨G,i,k,l⟩ := (locally_finite a h).small p
  rw [cover a h] at l
  exact (localDim_mono A (l.mono fun _ t => t.mpr)).trans
    (finite_bound_union a k (fun F f => ⟨(i f).1.1.closed,b F (i f)⟩) p)
end Oka.Grauert.AnalyticDimension
