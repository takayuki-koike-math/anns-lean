module

public import ANNSUedaBridge.FormalTensorSyzygies

/-! # ANNS IV.2.19. Base changing the actual presentation matrix on the same open -/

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

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

abbrev formalRow (J : DefiningIdeal R) (s : I → Coherence.Sec M B) (i : I) :
    Coherence.Sec (sheaf J M) (J.pre B) := expand J M B (s i)

abbrev formalMatrix (J : DefiningIdeal R) (r : K → I → Fun R B) (k : K) (i : I) :
    Fun (object J) (J.pre B) := fromScalar J B (r k i)

omit [Fintype I] in
theorem vals_formal (b : p.val ∈ B) (s : I → Coherence.Sec M B) (i : I) :
    vals (R:=object J) (M:=sheaf J M) (x:=p) (B:=J.pre B) b (formalRow J s) i =
      expanded J M p (vals b s i) := (expanded_germ J p b (s i)).symm

omit [Fintype I] [Fintype K] in
theorem cols_formal (b : p.val ∈ B) (r : K → I → Fun R B) (k : K) (i : I) :
    cols (R:=object J) (x:=p) (B:=J.pre B) b (formalMatrix J r) k i =
      entryAt J p (cols b r k i) := (Model.entry_germ J p b (r k i)).symm

theorem expanded_presents (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (e : Framed J B) {s : I → Coherence.Sec M B}
    {r : K → I → Fun R B} (g : Presents s r) :
    Presents (R:=object J) (M:=sheaf J M) (B:=J.pre B) (formalRow J s) (formalMatrix J r) := by
  intro p b
  apply le_antisymm
  · intro a ha
    have z : (∑ i, a i • expanded J M p (vals (x:=p.val) (B:=B) b s i)) = 0 := by
      refine Eq.trans ?_ (LinearMap.mem_ker.mp ha)
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun w : At (sheaf J M) p => a i • w) (vals_formal (p:=p) b s i).symm
    obtain ⟨v,w⟩ := relation_at h hj hm e g (p:=p) b a z
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨v,?_⟩
    funext i
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (w i)
    exact congrArg (v k * ·) (cols_formal (p:=p) b r k i)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have q : (∑ i, cols (x:=p.val) b r k i • vals (x:=p.val) b s i) = 0 :=
      (g p.val b).ge (Submodule.subset_span (mem_range_self k))
    have d := congrArg (expanded J M p) q
    rw [map_sum,map_zero] at d
    apply LinearMap.mem_ker.mpr
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) d
    rw [map_smulₛₗ,cols_formal (p:=p) (B:=B) b r k i,vals_formal (p:=p) b s i]


end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
