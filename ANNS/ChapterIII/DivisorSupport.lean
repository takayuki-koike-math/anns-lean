module

public import ANNS.ChapterIII.WeilDivisor

/-! # ANNS III.2.59. Finitely many components on compact sets and analyticity of the support -/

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

def through (L : Divisor R) (x : R.space) := {P : Component R | L.val P ≠ 0 ∧ x ∈ P.val}

def meeting (L : Divisor R) (K : Set R.space) :=
  {P : Component R | L.val P ≠ 0 ∧ (P.val ∩ K).Nonempty}

theorem finite_through (L : Divisor R) (x : R.space) : (through L x).Finite :=
  (locallyFinite L).point_finite x

theorem on_compact (L : Divisor R) (hk : IsCompact A) : (meeting L A).Finite := by
  apply ((locallyFinite L).finite_nonempty_inter_compact hk).subset
  rintro P ⟨hn,y,hy,hy'⟩
  exact ⟨y,⟨hn,hy⟩,hy'⟩

theorem near (L : Divisor R) (x : R.space) :
    ∀ᶠ y in 𝓝 x, through L y ⊆ through L x := by
  filter_upwards [(locallyFinite L).iInter_compl_mem_nhds (piece_closed L) x] with y h
  intro P hp
  by_contra hn
  exact (mem_iInter₂.mp h P hn) hp

theorem support_near (L : Divisor R) (x : R.space) :
    support L =ᶠ[𝓝 x] ⋃ P ∈ through L x, P.val := by
  filter_upwards [near L x] with y hy
  change y ∈ support L ↔ y ∈ ⋃ P ∈ through L x, P.val
  simp only [support,mem_ofPred_eq,mem_iUnion,exists_prop]
  exact ⟨fun ⟨P,hp,h⟩ ↦ ⟨P,hy (show P ∈ through L y from ⟨hp,h⟩),h⟩,
    fun ⟨P,hp,h⟩ ↦ ⟨P,hp.1,h⟩⟩

theorem analytic_support (h : IsComplexSpace R) (L : Divisor R) :
    AnalyticSubset R (support L) := by
  apply Branches.analytic_all.mpr
  intro x
  rw [setGerm_eq.mpr (support_near L x)]
  exact Branches.finite_union h x (fun P : Component R ↦ P.val) (finite_through L x)
    fun P ↦ Branches.analytic_all.mp P.property.1 x

theorem support_empty (L : Divisor R) : support L = ∅ ↔ L = 0 := by
  constructor
  · intro he
    apply ext
    intro P
    by_contra hn
    obtain ⟨x,hx⟩ := Component.nonempty P
    have : x ∈ support L := ⟨P,hn,hx⟩
    simp [he] at this
  rintro rfl
  ext x
  simp [support]

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
