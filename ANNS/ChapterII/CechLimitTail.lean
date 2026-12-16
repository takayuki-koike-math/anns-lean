module

public import ANNS.ChapterII.CechLimitStages
public import ANNS.ChapterII.CechLimitJoin

/-! # ANNS II.3.118. Propagate a prescribed absolutely convex neighborhood to every later stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures
attribute [local instance] reals scalarTower real_smul convex stage_group


def Neighborhood (i : ℕ) :=
  {U : Set (P.stage i) // U ∈ 𝓝 0 ∧ AbsConvex ℝ U}

theorem prolong (i : ℕ) (U : P.Neighborhood i) :
    ∃ V : P.Neighborhood (i+1), P.step i ⁻¹' V.val = U.val := by
  obtain ⟨V,hv,hc,he⟩ := extend_nhds (P.realStep i) (P.strict i).isEmbedding
    U.property.1 U.property.2
  exact ⟨⟨V,hv,hc⟩,he⟩

def tail (i : ℕ) (U : P.Neighborhood i) : ∀ n, P.Neighborhood (i+n)
  | 0 => U
  | n+1 => (P.prolong (i+n) (tail i U n)).choose

variable (i : ℕ) (U : P.Neighborhood i)

theorem tail_step (n : ℕ) (x : P.stage (i+n)) :
    P.step (i+n) x ∈ (P.tail i U (n+1)).val ↔ x ∈ (P.tail i U n).val :=
  Set.ext_iff.mp (P.prolong (i+n) (P.tail i U n)).choose_spec x

def piece (n : ℕ) : Set E := P.embed (i+n) '' (P.tail i U n).val

theorem piece_mono : Monotone (P.piece i U) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨x,hx,rfl⟩
  exact ⟨_,(P.tail_step i U n x).mpr hx,P.compatible _ _⟩

theorem monotone_for_tail (n : ℕ) (x : P.stage i) :
    ∃ u, P.embed (i+n) u = P.embed i x := by
  induction n with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨_,(P.compatible (i+n) y).trans hy⟩

theorem piece_start (n : ℕ) (x : P.stage i) (hx : P.embed i x ∈ P.piece i U n) :
    x ∈ U.val := by
  induction n with
  | zero =>
    obtain ⟨y,hy,h⟩ := hx
    exact P.injective i h ▸ (show y ∈ U.val from hy)
  | succ n ih =>
    obtain ⟨y,hy,h⟩ := hx
    obtain ⟨u,hu⟩ := P.monotone_for_tail i n x
    have he : P.step (i+n) u = y := P.injective _ ((P.compatible _ u).trans
      (hu.trans h.symm))
    exact ih ⟨u,(P.tail_step i U n u).mp (he.symm ▸ hy),hu⟩

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
