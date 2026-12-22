module

public import ANNSUedaBridge.FormalIVDoubleStage
public import ANNSUedaBridge.FormalIVFiniteKernel
public import ANNSUedaBridge.FormalIVStageCriteria

/-! # ANNS IV.2.14. Reduction to open Stein neighbourhoods in the finite analytic spaces -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

open JetStage

theorem stage_flat (h : IsFormal R) (k : IsCompact K) (l : IsCompact L)
    (i : K ⊆ L) (n : ℕ)
    (r : (Near.restrict (R := stage R n) (onStage_mono i n)).Flat) :
    (stageCut i n).Flat := by
  let u := traceEquiv h l n
  let v := traceEquiv h k n
  let p := Near.restrict (R := stage R n) (onStage_mono i n)
  have a : u.toRingHom.Flat := RingHom.Flat.of_bijective u.bijective
  have b : v.symm.toRingHom.Flat := RingHom.Flat.of_bijective v.symm.bijective
  have e : v.symm.toRingHom.comp (p.comp u.toRingHom) = stageCut i n :=
    RingHom.ext fun s => v.symm_apply_eq.mpr (trace_natural h k l i n s).symm
  exact e ▸ (a.comp r).comp b

theorem first_finite (h : IsFormal R) (k : IsCompact K)
    (g : (Near.idealOn (ideal (stage R 1)) (onStage R K 1)).FG) :
    (RingHom.ker (recut R K (Nat.zero_le 1))).FG := by
  rw [recut_kernel_zero h k]
  obtain ⟨m,a,v⟩ := Submodule.fg_iff_exists_fin_generating_family.mp g
  have w : Ideal.span (range a) = Near.idealOn (ideal (stage R 1)) (onStage R K 1) := v
  rw [← w,Ideal.map_span,← range_comp]
  exact Submodule.fg_span (finite_range _)

theorem stage_noetherian (h : IsFormal R) (k : IsCompact K) (n : ℕ)
    (g : IsNoetherianRing (Traces R K n)) :
    IsNoetherianRing (Stage R K n) :=
  isNoetherianRing_of_ringEquiv _ (traceEquiv h k n).symm

theorem laws_of_open (h : IsFormal R) (k : IsCompact K)
    (lift : ∀ n, Near.NearOpen (onStage R K (n+1)) (R := stage R (n+1))
      (fun V => Surjective ((thick (ideal (stage R (n+1))) n).restriction V)))
    (pow : ∀ n j : ℕ, Near.NearOpen (onStage R K n) (R := stage R n)
      (fun V => (powerIdeal (ideal (stage R n)) j).onOpen V =
        (ideal (stage R n)).onOpen V ^ j)) : FiniteLaws R K where
  onto n := recut_onto h k (Nat.le_succ n)
    (Near.toJets_onto (example_2_9 (h.finite (n+1))) (onStage_compact k (n+1)) n (lift n))
  kernel := fun {m n} e => recut_kernel_power h k e
    (Near.idealOn_power (ideal (stage R n)) (m+1) (pow n (m+1)))

theorem input_of_open (h : IsFormal R) (k : IsCompact K)
    (lift : ∀ n, Near.NearOpen (onStage R K (n+1)) (R := stage R (n+1))
      (fun V => Surjective ((thick (ideal (stage R (n+1))) n).restriction V)))
    (pow : ∀ n j : ℕ, Near.NearOpen (onStage R K n) (R := stage R n)
      (fun V => (powerIdeal (ideal (stage R n)) j).onOpen V =
        (ideal (stage R n)).onOpen V ^ j))
    (g : (Near.idealOn (ideal (stage R 1)) (onStage R K 1)).FG)
    (a : IsNoetherianRing (Traces R K 0)) : FiniteInput R K where
  toFiniteLaws := laws_of_open h k lift pow
  noeth := stage_noetherian h k 0 a
  finite := first_finite h k g

end Compact

end ANNS.ChapterIV.SteinLimit
