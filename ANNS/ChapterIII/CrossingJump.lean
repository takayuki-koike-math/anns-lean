module

public import ANNS.ChapterIII.CrossingPolar
public import ANNS.ChapterIII.NodeComponents

/-! # ANNS III.2.94. The jump is locally constant off the pole and attains both values in every neighborhood. -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace Crossing

open Node NodeBranches Plurisubharmonic.Poles

theorem nearby {i j : Fin 2} (hne : i ≠ j) {P : J.object.space → Prop}
    (hP : ∀ᶠ z in 𝓝 (origin : J.object.space), P z) :
    ∃ y, P y ∧ y ∈ side i ∧ y ∉ side j ∧ y ≠ origin := by
  by_contra h
  apply hne
  apply line_le
  apply Branches.set_le.mpr
  filter_upwards [hP] with y hy
  intro hi
  by_contra hn
  exact h ⟨y,hy,hi,hn,fun h' ↦ hn (h'.symm ▸ (show (origin : J.object.space) ∈ side j from rfl))⟩

theorem both {P : J.object.space → Prop} (hP : ∀ᶠ z in 𝓝 (origin : J.object.space), P z) :
    (∃ y,P y ∧ y ≠ origin ∧ jump y = 0) ∧ (∃ y,P y ∧ y ≠ origin ∧ jump y = 1) := by
  obtain ⟨x,hx,hi,_,hx'⟩ := nearby one_ne_zero hP
  obtain ⟨y,hy,_,hj,hy'⟩ := nearby zero_ne_one hP
  exact ⟨⟨x,hx,hx',ite_eq_left hi⟩,⟨y,hy,hy',ite_eq_right hj⟩⟩

theorem side_closed (i : Fin 2) : IsClosed (side i) := by
  have h : Continuous (fun z : J.object.space ↦ (z.val : H 2) i) :=
    (continuous_apply i).comp J.inclusion_closed.continuous
  exact isClosed_eq h continuous_const

theorem locally_constant {x : J.object.space} (hx : x ≠ origin) :
    ∀ᶠ y in 𝓝 x, jump y = jump x := by
  by_cases h : x ∈ side 1
  · have hn : x ∉ side 0 := by
      intro he
      apply hx
      apply Subtype.ext
      funext i
      fin_cases i
      · exact he
      · exact h
    filter_upwards [(side_closed 0).isOpen_compl.mem_nhds hn] with y hy
    have hs : y ∈ side 1 := (show y ∈ side 0 ∪ side 1 from cover.ge trivial).resolve_left hy
    exact (show jump y = 0 from ite_eq_left hs).trans (show jump x = 0 from ite_eq_left h).symm
  filter_upwards [(side_closed 1).isOpen_compl.mem_nhds h] with y hy
  exact (show jump y = 1 from ite_eq_right hy).trans (show jump x = 1 from ite_eq_right h).symm

theorem jump_psh : PshOn (base space) jump {origin}ᶜ := by
  intro x hx
  obtain ⟨a⟩ := patch_exists space x
  exact ⟨a,univ,_,isOpen_univ,trivial,constant _ (jump x),locally_constant hx⟩

end Crossing

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
