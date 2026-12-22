module

public import ANNSUedaBridge.RossiResidual

/-! # ANNS IV.6.15. One exponent valid for all covers inside a chosen neighborhood -/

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

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
namespace RossiTest
attribute [local instance] has_ext
variable {R : LocRingSpC} {I : Type} {B : I → Opens R.space} {U V : Opens R.space}

open Exceptional Contraction Exhaustion Plurisubharmonic.Space
variable {Z : Set R.space}

/-- A version of (308) for the scalar sheaf, with the existential quantifiers
in the order required by the proof of the formal principle. -/
theorem formula_308 (h : IsComplexSpace R) (r : RossiBasis h Z) (v : Z ⊆ U) :
    ∃ W : Opens R.space, Z ⊆ W ∧ W ≤ U ∧ IsCompact (closure (W : Set R.space)) ∧
      ∃ n : ℕ, Injective (Rossi.restriction (open_complex h W) (Subtype.val ⁻¹' Z)
        (scalars (R.restrict W)) (n+1) 1) := by
  obtain ⟨f,a,g⟩ := r
  obtain ⟨δ,hδ,b⟩ := g U v
  obtain ⟨i,c,k,t⟩ := b δ hδ le_rfl
  exact ⟨sublevel a.continuous δ,i,subset_closure.trans k,c,exponent h t⟩

theorem strong_308 (h : IsComplexSpace R) (m : IsComplexManifold R)
    (s : StronglyOneConvex h) (v : compactLocus R ⊆ U) :
    ∃ W : Opens R.space, compactLocus R ⊆ W ∧ W ≤ U ∧ IsCompact (closure (W : Set R.space)) ∧
      ∃ n : ℕ, Injective (Rossi.restriction (open_complex h W) (Subtype.val ⁻¹' compactLocus R)
        (scalars (R.restrict W)) (n+1) 1) :=
  formula_308 h (Bump.intrinsic_basis h m s) v

end RossiTest
end
end ANNS.ChapterIV.JetTopology
