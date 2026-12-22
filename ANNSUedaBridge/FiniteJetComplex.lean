module

public import ANNSUedaBridge.FiniteJetPowers
public import ANNS.ChapterIII.ClosedComplexSpace

/-! # ANNS IV.2.21–22. Powers remain coherent and the numbered finite stages are complex spaces -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace JetStage


variable {B A : Opens R.space}

open scoped Pointwise
theorem generators_power (s : Fin m → Ringed.Sections R.space B) (h : x ∈ B) (n : ℕ) :
    generatedAt (R:=R) s h ^ n =
      Ideal.span (germAt R h '' ((Set.range s) ^ n)) := by
  rw [Set.image_pow,← Set.range_comp,generatedAt]
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih => rw [pow_succ,pow_succ,ih,Ideal.span_mul_span]; rfl

theorem finite_power (hj : LocallyFinitelyGenerated J.asModule) (n : ℕ) :
    LocallyFinitelyGenerated (powerIdeal J n).asModule := by
  apply (powerIdeal J n).finite_iff.mpr
  intro p
  obtain ⟨B,u,m,s,t⟩ := J.finite_iff.mp hj p
  let T : Set (Ringed.Sections R.space B) := Set.range s ^ n
  have a : T.Finite := by
    unfold T
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ];exact ih.mul (Set.finite_range s)
  let _ := a.fintype
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨B,u,_,fun i => (e i).val,?_⟩
  intro y hy
  rw [power_at,t y hy,generators_power,generatedAt]
  have h : Set.range (fun i => (e i).val) = T :=
    e.surjective.range_comp (fun q : T => q.val) |>.trans Subtype.range_coe
  exact congrArg Ideal.span ((congrArg (Set.image (germAt R hy)) h.symm).trans (Set.range_comp _ _).symm)

theorem coherent_power (r : IsComplexSpace R) (hj : J.IsCoherent) (n : ℕ) :
    (powerIdeal J n).IsCoherent :=
  r.coherent.sub (powerIdeal J n).sub.ι (finite_power hj.1 n)

theorem jet_complex (r : IsComplexSpace R) (hj : J.IsCoherent) (n : ℕ) :
    IsComplexSpace (powerIdeal J (n+1)).object :=
  (powerIdeal _ _).closed_space r (finite_power hj.1 _)

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
