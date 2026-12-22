module

public import ANNSUedaBridge.FormalAdicSolve
public import ANNSUedaBridge.FormalAdicCartan

/-! # ANNS IV.2.18. Sections of ideal powers over a Stein chart with a fixed tuple of generators -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

namespace OpenTower

open Oka.Grauert Oka.Stein
open scoped Pointwise

theorem span_sections (h : IsComplexSpace R) (s : SteinOpen (ThickModel.functions h) B)
    (hj : J.IsCoherent) (f : Fin m → Ringed.Sections R.space B)
    (gen : ∀ y (hy : y ∈ B), J.atPoint y = generatedAt (R:=R) f hy) :
    J.onOpen B = Ideal.span (range f) := by
  have t (i : Fin m) : f i ∈ J.onOpen B := (J.onOpen_iff _).mpr fun y =>
    (gen y.val y.property).ge (Ideal.subset_span (mem_range_self i))
  let a : Fin m → Coherence.Sec J.asModule B := fun i => ⟨f i,t i⟩
  have u := J.spans_of_atPoint a fun y hy => (gen y hy).le
  refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact t i))
  intro z hz
  obtain ⟨b,e⟩ := solve h s hj u ⟨z,hz⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  have c := congrArg (Oka.Transfer.action J.sub.ι B) e
  rw [map_sum] at c
  exact ⟨b,c⟩

theorem tuple_power (f : Fin m → Ringed.Sections R.space B) (n : ℕ) :
    ∃ (k : ℕ) (g : Fin k → Ringed.Sections R.space B), range g = (range f) ^ n := by
  let T := range f ^ n
  have a : T.Finite := by
    unfold T
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ih.mul (finite_range f)
  let _ := a.fintype
  let e := (Fintype.equivFin T).symm
  exact ⟨_, fun i => (e i).val,
    (e.surjective.range_comp (fun q : T => q.val)).trans Subtype.range_coe⟩

theorem power_span (S : Set (Ringed.Sections R.space B)) (n : ℕ) :
    Ideal.span (S ^ n) = (Ideal.span S) ^ n := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih => rw [pow_succ,pow_succ,← ih,Ideal.span_mul_span]

theorem power_sections (h : IsComplexSpace R) (s : SteinOpen (ThickModel.functions h) B)
    (hj : J.IsCoherent) (f : Fin m → Ringed.Sections R.space B)
    (gen : ∀ y (hy : y ∈ B), J.atPoint y = generatedAt (R:=R) f hy) (n : ℕ) :
    (powerIdeal J n).onOpen B = (J.onOpen B) ^ n := by
  obtain ⟨k,g,e⟩ := tuple_power (R:=R) f n
  have u (y) (hy : y ∈ B) :
      (powerIdeal J n).atPoint y = generatedAt (R:=R) g hy := by
    rw [power_at,gen y hy,generators_power,← e,← Set.range_comp]
    rfl
  rw [span_sections h s (coherent_power h hj n) g u,e,power_span,span_sections h s hj f gen]

end OpenTower

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
