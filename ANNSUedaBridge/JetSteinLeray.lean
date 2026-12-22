module

public import ANNSUedaBridge.JetSteinVanishing

/-! # ANNS IV.2.28. A common Leray cover and lifts on each open. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology
open Oka.Grauert
open scoped Center.Layer

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

include hr hc in
theorem lift_stein (hs : SteinOpen (Center.functions C) U) (a : (jets C n).group U) :
    ∃ b : (jets C (n+1)).group U,∀ p : U,cut p.val (Nat.le_succ n) (b.val p) = a.val p := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := Center.second_countable hc
  have e := TraceOpen.subsingleton U (degree C n).sheaf 1
    (layer_vanish hr hc hs n 1 Nat.zero_lt_one)
  obtain ⟨b,hb⟩ := lift_of_H1_zero (jetRow_exact C n) U e a
  exact ⟨b,fun p => congrArg (fun z : (jets C n).group U => z.val p) hb⟩

theorem intersection_stein_aux {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {A : Oka.Stein.Functions Y} {P : I → Opens Y} (h : ∀ i,SteinOpen A (P i))
    (t : Fin (n+1) → I) : SteinOpen A (meet (X := TopCat.of Y) P t) := by
  have e : meet (X := TopCat.of Y) P t = Finset.univ.inf (P ∘ t) := by
    apply le_antisymm
    · exact Finset.le_inf (fun i _ _ hx => hx i)
    exact fun _ hx i => Finset.inf_le (f := P ∘ t) (Finset.mem_univ i) hx
  rw [e]
  exact finite_stein _ (fun i => h (t i)) _ Finset.univ_nonempty

include hr hc in
theorem jet_leray (ht : iSup T = ⊤) (hs : ∀ i,SteinOpen (Center.functions C) (T i))
    (n : ℕ) : Leray (jets C n).sheaf T := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := Center.second_countable hc
  exact ⟨ht,fun _ t _ q hq => TraceOpen.subsingleton _ _ _
    (jets_vanish hr hc (intersection_stein_aux hs t) n q hq)⟩

include hr hc in
theorem represent (ht : iSup T = ⊤) (hs : ∀ i,SteinOpen (Center.functions C) (T i))
    (x : (jets C n).HOne) : ∃ c : Cycle (jets C n) T,c.cohomology = x := by
  have h := jet_leray hr hc ht hs n
  have := theorem_3_79_ii h 1
  obtain ⟨z,rfl⟩ := (AddCommGrpCat.epi_iff_surjective (comparison _ 1 h.1)).mp inferInstance x
  obtain ⟨a,ha,rfl⟩ := cl_surj (F := (jets C n).sheaf) (U := T) (n := 1) z
  refine ⟨Cycle.ofClosed a ha ht,?_⟩
  exact congrArg (kappa (jets C n).sheaf 1 ht)
    (cl_eq_mk _ _ _ _ (Cycle.edges_ofClosed a ha ht))

end JetSystem
end
end ANNS.ChapterIV.JetTopology
