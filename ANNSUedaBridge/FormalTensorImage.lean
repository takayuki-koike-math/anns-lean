module

public import ANNSUedaBridge.FormalTensorExtended

/-! # ANNS IV.2.19. Image and kernel formulas for positive powers in the completed module -/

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

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

theorem expanded_natural (J : DefiningIdeal R) (p : J.base) (f : M ⟶ N) (s : At M p.val) :
    atMap (R:=object J) (morphism J f) p (expanded J M p s) =
      expanded J N p (atMap f p.val s) := by
  obtain ⟨B,_,b,t,rfl⟩ := atGerm_exists M (show p.val ∈ (⊤ : Opens R.space) from trivial) s
  rw [expanded_germ,atGerm_map,atGerm_map,expanded_germ]
  exact congrArg (Division.secGerm J N p b)
    (onVectors_fromOpen (J:=J) f (U:=J.pre B) (B:=B) (fun q => q.property) t)

theorem expanded_top (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (p : J.base) :
    Submodule.span (LocalRing (object J) p) (Set.range (expanded J M p)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨I,t,a,s,rfl⟩ := Division.expanded_span h hj hm p z
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self (s i)))

theorem image_of_completion (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (p : J.base) (f : M ⟶ N) :
    LinearMap.range (atMap (R:=object J) (morphism J f) p) =
      Submodule.span (LocalRing (object J) p)
        (expanded J N p '' (LinearMap.range (atMap f p.val) : Set (At N p.val))) := by
  rw [← Submodule.map_top,← expanded_top h hj hm p,Submodule.map_span,← Set.range_comp]
  apply congrArg (Submodule.span _)
  change _ = expanded J N p '' Set.range (atMap f p.val)
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun z => expanded_natural J p f z)

namespace Powers

theorem completed_image (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (p : J.base) (n : ℕ) :
    LinearMap.range (atMap (R:=object J) (morphism J (inc J M n)) p) =
      part ((extendedIdeal J).atPoint p) (At (sheaf J M) p) n := by
  rw [image_of_completion h hj (coherent h hj hm n),image h hj hm,extendedIdeal_at,
    part,part,← Ideal.map_pow]
  exact semilinear_power _ (expanded_top h hj hm p) _

theorem completed_kernel (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (n : ℕ) (p : J.base) (z : At (sheaf J M) p) :
    atMap (R:=object J) (morphism J (proj J M n)) p z = 0 ↔
      z ∈ part ((extendedIdeal J).atPoint p) (At (sheaf J M) p) n := by
  rw [← completed_image h hj hm p n]
  exact exactAt (Completed.exact h hj (short J M n) (coherent h hj hm n) hm) p z

end Powers


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
