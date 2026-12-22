module

public import ANNSUedaBridge.FiniteJetSheaf

/-! # ANNS IV.2.21–22. Truncation from the complete sheaf and between orders -/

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


def truncate (J : DefiningIdeal R) (n : ℕ) (U : Opens C) :
    Model.Sec J U →+* Sec J n U where
  toFun s := ⟨fun p => level _ n (s.val p),fun p => s.property p n⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (level _ _))
  map_one' := Subtype.ext (funext fun _ => map_one (level _ _))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (level _ _) _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (level _ _) _ _)

theorem truncate_analytic {B : Opens R.space} (u : ∀ p : U,p.val.val ∈ B)
    (s : Ringed.Sections R.space B) :
    truncate J n U (Model.fromOpen J u s) = fromOpen J n u s := rfl

def recut (J : DefiningIdeal R) (h : m ≤ n) (U : Opens C) :
    Sec J n U →+* Sec J m U where
  toFun s := ⟨fun p => lower _ h (s.val p),by
    intro p
    obtain ⟨B,r,b,t⟩ := s.property p
    refine ⟨B,r,b,?_⟩
    filter_upwards [t] with y hy
    intro u w
    exact congrArg (lower _ h) (hy u w)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (lower _ h))
  map_one' := Subtype.ext (funext fun _ => map_one (lower _ h))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (lower _ h) _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (lower _ h) _ _)

theorem recut_truncate (h : m ≤ n) (s : Model.Sec J U) :
    recut J h U (truncate J n U s) = truncate J m U s :=
  Subtype.ext (funext fun p => compat (s.val p) h)

theorem recut_self (s : Sec J n U) : recut J le_rfl U s = s := by
  apply Subtype.ext
  funext p
  change lower _ le_rfl (s.val p) = _
  obtain ⟨x,h⟩ := Ideal.Quotient.mk_surjective (s.val p)
  rw [← h]
  rfl

theorem recut_comp {l : ℕ} (i : l ≤ m) (j : m ≤ n) (s : Sec J n U) :
    recut J i U (recut J j U s) = recut J (i.trans j) U s :=
  Subtype.ext (funext fun p => through _ _ (s.val p))

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
