module

public import Oka.ConvexLocalPull

/-! Shrink a Stein polyhedron after taking its full inverse image on the original space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Model
open Stein.Open
variable (M : Model A U)

def inside (V : Opens X) : Opens M.Y :=
  ⟨(M.j '' ((Subtype.val : U → X) ⁻¹' V)ᶜ)ᶜ,
    (M.proper.isClosedMap _ (V.isOpen.preimage continuous_subtypeVal).isClosed_compl).isOpen_compl⟩

theorem mem_inside {w : M.Y} :
    w ∈ M.inside V ↔ ∀ y : U, M.j y = w → y.val ∈ V := by
  constructor
  · intro hw y e
    exact Classical.byContradiction fun h => hw ⟨y,h,e⟩
  · rintro h ⟨y,hy,e⟩
    exact hy (h y e)

theorem back_inside (V : Opens X) : M.back (M.inside V) ≤ V := by
  rintro _ ⟨x,hx,rfl⟩
  exact (M.mem_inside.mp hx) x rfl

theorem compact_trace (hk : IsCompact K) (hu : K ⊆ U) :
    IsCompact (M.trace K) :=
  (compact_inside hk hu).image M.j.hom.continuous

theorem choose_piece (hk : IsCompact K) (hu : K ⊆ U) (hv : A.hull K ⊆ V) :
    ∃ P : Piece M.B, M.back P.outer ≤ V ∧ K ⊆ M.back P.inner := by
  have h : M.B.hull (M.trace K) ⊆ M.inside V := by
    intro w hw
    apply M.mem_inside.mpr
    rintro y rfl
    exact hv (M.hull_trace hw)
  obtain ⟨P,i,d⟩ := piece_inside M.stein (M.compact_trace hk hu) h
  refine ⟨P,(M.back_mono i).trans (M.back_inside V),fun x hx => ?_⟩
  exact (M.back_iff ⟨x,hu hx⟩).mpr (d ⟨⟨x,hu hx⟩,hx,rfl⟩)

theorem compact_piece (P : Piece M.B) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ U ∧ (M.back P.outer : Set X) ⊆ L := by
  refine ⟨_,(M.proper.isCompact_preimage P.compact).image continuous_subtypeVal,?_,?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,P.to_B hy,rfl⟩

end Model
end Oka.Grauert.Convexity
