module

public import ANNS.ChapterIII.IrreducibleComponents
public import ANNS.ChapterIII.PureDimension

/-! # ANNS III.2.46. Local constancy on the reduced regular locus and realization of branch dimensions -/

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

namespace Dimension

open Branches
open scoped ENat

open Components
variable {p q : R.space}

theorem local_reduction (R : LocRingSpC) (p : R.space) :
    localDim R p = localDim (Reduction.object R) ((Reduction.topology R).symm p) := by
  rw [reduction_local,Homeomorph.apply_symm_apply]

theorem regular_near (hp : p ∈ regularSet R) :
    ∀ᶠ y in 𝓝 p, localDim R y = localDim R p := by
  obtain ⟨n,U,D,hu,e⟩ := hp
  let f := (Reduction.topology R).symm
  have he : localDim R p = n := (local_reduction R p).trans (smooth ⟨U,D,hu,e⟩)
  filter_upwards [f.continuous.continuousAt.eventually (U.isOpen.eventually_mem hu)] with y hy
  exact (local_reduction R y).trans ((smooth ⟨U,D,hy,e⟩).trans he.symm)

theorem regular_constant (hs : A ⊆ regularSet R) (hc : IsPreconnected A)
    (hp : p ∈ A) (hq : q ∈ A) : localDim R p = localDim R q := by
  have := isPreconnected_iff_preconnectedSpace.mp hc
  have hh : IsLocallyConstant (fun z : A ↦ localDim R z.val) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
      continuous_subtypeVal.continuousAt.eventually (regular_near (hs z.property))
  exact hh.apply_eq_of_preconnectedSpace ⟨p,hp⟩ ⟨q,hq⟩

theorem branch_realized (h : IsComplexSpace R) {P : SetGerm R p}
    (hc : Component R p ⊤ P) {N : Set R.space} (hn : N ∈ 𝓝 p) :
    ∃ y ∈ N, y ∈ regularSet R ∧ localDim R y = ofGerm R p P ∧ p ∈ closure (part R y) := by
  obtain ⟨C,hC,hN,hr,hd,hp,_⟩ := branch_piece h hc hn
  obtain ⟨y,hy⟩ := hC.nonempty
  exact ⟨y,hN hy,hr hy,hd y hy,
    closure_mono (hC.isPreconnected.subset_connectedComponentIn hy hr) hp⟩

theorem realized (h : IsComplexSpace R) (p : R.space) {N : Set R.space} (hn : N ∈ 𝓝 p) :
    ∃ y ∈ N, y ∈ regularSet R ∧ localDim R y = localDim R p ∧ p ∈ closure (part R y) := by
  obtain ⟨P,hP,he⟩ := (component_max h p).1
  obtain ⟨y,hy,hr,hd,hp⟩ := branch_realized h hP hn
  exact ⟨y,hy,hr,hd.trans he,hp⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
