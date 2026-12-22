module

public import ANNSUeda.Suspension.AnnulusConnected

/-! # ANNS IV.7. Exactly two connected components on the elliptic curve. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {ε : ℝ} {ζ ξ : ℂ}

def overlap (ε : ℝ) :=
  (S.projection '' S.innerA) ∩ (S.projection '' collar ε)

def minus (ε : ℝ) := S.projection '' band (1-ε) 1
def plus (ε : ℝ) := S.projection '' band 1 (1+ε)

theorem narrow_pos (he : S.Narrow ε) : 0 < 1-ε :=
  lt_of_le_of_lt (norm_nonneg _) he.2.1

theorem overlap_eq (he : S.Narrow ε) : S.overlap ε = S.minus ε ∪ S.plus ε := by
  ext t
  constructor
  · rintro ⟨h,ζ,hζ,rfl⟩
    rcases lt_trichotomy ‖ζ‖ 1 with ht|ht|ht
    · exact .inl ⟨ζ,⟨hζ.1,ht⟩,rfl⟩
    · exact (S.same_radius he hζ ht h).elim
    · exact .inr ⟨ζ,⟨ht,hζ.2⟩,rfl⟩
  · rintro (⟨ζ,hζ,rfl⟩|⟨ζ,hζ,rfl⟩)
    · have hb : ζ ∈ collar ε := ⟨hζ.1,hζ.2.trans (by linarith [he.1])⟩
      exact ⟨⟨ζ,S.inner_negative he hb hζ.2,rfl⟩,ζ,hb,rfl⟩
    · have hb : ζ ∈ collar ε := ⟨lt_trans (by linarith [he.1]) hζ.1,hζ.2⟩
      exact ⟨⟨_,S.inner_positive he hb hζ.1,S.projection_shift ζ⟩,ζ,hb,rfl⟩

theorem disjoint_sides (he : S.Narrow ε) : Disjoint (S.minus ε) (S.plus ε) := by
  apply disjoint_left.mpr
  rintro _ ⟨ζ,hζ,rfl⟩ ⟨ξ,hξ,e⟩
  have h1 : ζ ∈ collar ε := ⟨hζ.1,hζ.2.trans (by linarith [he.1])⟩
  have h2 : ξ ∈ collar ε := ⟨lt_trans (by linarith [he.1]) hξ.1,hξ.2⟩
  obtain rfl := S.injective_proj (S.thinB he) h2 h1 e
  exact (not_lt_of_ge hξ.1.le) hζ.2

theorem two_components (he : S.Narrow ε) :
    S.overlap ε = S.minus ε ∪ S.plus ε ∧ Disjoint (S.minus ε) (S.plus ε) ∧
    IsConnected (S.minus ε) ∧ IsConnected (S.plus ε) ∧
    (∀ t ∈ S.minus ε, connectedComponentIn (S.overlap ε) t = S.minus ε) ∧
    (∀ t ∈ S.plus ε, connectedComponentIn (S.overlap ε) t = S.plus ε) := by
  have h1 : IsConnected (S.minus ε) :=
    S.projected_connected (S.narrow_pos he) (by linarith [he.1])
  have h2 : IsConnected (S.plus ε) :=
    S.projected_connected zero_lt_one (by linarith [he.1])
  have o1 : IsOpen (S.minus ε) := S.projected_open (S.narrow_pos he)
  have o2 : IsOpen (S.plus ε) := S.projected_open zero_lt_one
  have d := S.disjoint_sides he
  rw [S.overlap_eq he]
  refine ⟨rfl,d,h1,h2,?_,?_⟩
  · intro t ht
    have hs := h1.isPreconnected.subset_connectedComponentIn ht
      (subset_union_left (s := S.minus ε) (t := S.plus ε))
    exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      o1 o2 d (connectedComponentIn_subset _ _) ⟨_,hs ht,ht⟩) hs
  · intro t ht
    rw [union_comm]
    have hs := h2.isPreconnected.subset_connectedComponentIn ht
      (subset_union_left (s := S.plus ε) (t := S.minus ε))
    exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      o2 o1 d.symm (connectedComponentIn_subset _ _) ⟨_,hs ht,ht⟩) hs

end Data

end
end ANNS.ChapterIV.Suspension
