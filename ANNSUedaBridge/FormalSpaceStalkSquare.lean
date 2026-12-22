module

public import ANNSUedaBridge.FormalSpaceEquality
public import ANNSUedaBridge.FormalSpaceValues

/-! # ANNS IV.2.18. Equality of composites, transport of the vanishing ideal along a homeomorphism -/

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


variable {S T : LocRingSpC}

theorem square (f : R ⟶ S) (g : S ⟶ T) (u : R ⟶ T) (b : R.space → S.space)
    (e : ∀ x, f.val.base x = b x) (v : ∀ x, g.val.base (b x) = u.val.base x)
    (w : ∀ x (a : LocalRing T (u.val.base x)),
      pullAt f (e x) (pullAt g (v x) a) = u.val.stalkMap x a) :
    f ≫ g = u := by
  let d : ∀ x, (f ≫ g).val.base x = u.val.base x :=
    fun x => (congrArg g.val.base (e x)).trans (v x)
  refine maps_equal (f:=f ≫ g) (g:=u) d ?_
  intro x
  rw [← pullAt_comp f g (f ≫ g) rfl (e x) (v x) (d x)]
  exact RingHom.ext (w x)

end JetStage
namespace Intrinsic
variable {S : LocRingSpC}

theorem vanish_homeo (f : S ⟶ R) (e : Topology.IsInducing f.val.base)
    (v : Surjective f.val.base) (p : S.space) (a : LocalRing R (f.val.base p)) :
    f.val.stalkMap p a ∈ (ideal S).atPoint p ↔ a ∈ (ideal R).atPoint (f.val.base p) := by
  rw [vanish_range f e,v.range_eq]

theorem intrinsic_ker (f : S ⟶ R) (e : Topology.IsInducing f.val.base)
    (v : Surjective f.val.base) (h : IsComplexSpace S) (p : S.space) :
    (ideal R).atPoint (f.val.base p) = (RingHom.ker (f.val.stalkMap p).hom).radical := by
  apply Ideal.ext
  intro a
  rw [← vanish_homeo f e v,ideal,← Reduction.nil_eq h,Reduction.mem_nil]
  change _ ↔ ∃ k : ℕ, (f.val.stalkMap p).hom (a ^ k) = 0
  simp only [map_pow,IsNilpotent]

end Intrinsic
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
