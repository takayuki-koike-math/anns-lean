module

public import ANNS.ChapterIII.DivisorRestriction
public import ANNS.ChapterIII.AnalyticCoverMember

/-! # ANNS III.2.59. Lifting components through an intermediate open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

open Components

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

variable {S : LocRingSpC} (j : T ⟶ S) [LocallyRingedSpace.IsOpenImmersion j.val]

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem extend_to_middle (h : IsComplexSpace R) (k : IsComplexSpace T) (hd : ConstantDim S)
    {P : Component S} (ha : AnalyticSubset R A) (hi : Components.Irreducible R A)
    (he : A ⊆ (i ≫ j).val.base ⁻¹' P.val) :
    ∃ M : Component T, Over j M P ∧ A ⊆ i.val.base ⁻¹' M.val := by
  let E := j.val.base ⁻¹' P.val
  have a : AnalyticSubset T E := analytic_preimage P.property.1 j
  let F (Z : components T E) := i.val.base ⁻¹' Z.val
  have hf : LocallyFinite F := (locally_finite k a).preimage_continuous i.val.base.hom.continuous
  have e : A ⊆ ⋃ Z, F Z := by
    intro x hx
    obtain ⟨Z,hz,hy⟩ := mem_sUnion.mp ((cover k a).ge (show i.val.base x ∈ E from he hx))
    exact mem_iUnion.mpr ⟨⟨Z,hz⟩,hy⟩
  obtain ⟨Z,hz⟩ := hi.member h ha hf (fun z ↦ analytic_preimage z.property.1.1 i) e
  exact ⟨⟨Z.val,open_prime j k hd P Z.property⟩,Z.property,hz⟩

theorem over_comp (h : IsComplexSpace R) (k : IsComplexSpace T) (hd : ConstantDim S)
    (Q : Component R) (P : Component S) :
    Over (i ≫ j) Q P ↔ ∃ M : Component T, Over i Q M ∧ Over j M P := by
  constructor
  · intro q
    obtain ⟨M,hm,e⟩ := extend_to_middle i j h k hd q.1.1 q.1.2.1 q.1.2.2
    refine ⟨M,⟨⟨q.1.1,q.1.2.1,e⟩,?_⟩,hm⟩
    intro B hb hB
    exact q.2 ⟨hb.1,hb.2.1,fun x hx ↦ hm.1.2.2 (hb.2.2 hx)⟩ hB
  rintro ⟨M,q,m⟩
  refine ⟨⟨q.1.1,q.1.2.1,fun x hx ↦ m.1.2.2 (q.1.2.2 hx)⟩,?_⟩
  intro B hb hB
  obtain ⟨N,hn,e⟩ := extend_to_middle i j h k hd hb.1 hb.2.1 hb.2.2
  have hs := contains i h k q N.property.1 (Subset.trans hB e)
  have ee : M.val = N.val := Subset.antisymm hs (m.2 hn.1 hs)
  exact q.2 ⟨hb.1,hb.2.1,by rw [ee]; exact e⟩ hB

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
