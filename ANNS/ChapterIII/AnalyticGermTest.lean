module

public import ANNS.ChapterIII.PrimeGerm
public import ANNS.ChapterIII.SpaceZeroSets

/-! # ANNS III.2.44. Analyticity is a local property on a complex ringed space -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

theorem equations_iff :
    Analytic R x (setGerm R x A) ↔
    ∃ V : Opens R.space, x ∈ V ∧ ∃ (m : ℕ) (s : Fin m → Sections R.space V),
      ∀ y : V, y.val ∈ A ↔ ∀ i, R.value y (s i) = 0 := by
  constructor
  · rintro ⟨U,hx,m,s,he⟩
    obtain ⟨N,hN,ho,hn⟩ := mem_nhds_iff.mp (setGerm_eq.mp he)
    let V : Opens R.space := U ⊓ ⟨N,ho⟩
    have e : V ≤ U := inf_le_left
    refine ⟨V,⟨hx,hn⟩,m,shrinkTuple e s,fun y ↦ ?_⟩
    rw [← zeros_iff (R := R) _ y.property,zeroSet_shrink,Set.mem_inter_iff]
    exact (Iff.symm (hN y.property.2)).trans (and_iff_left y.property).symm
  rintro ⟨U,hx,m,s,he⟩
  refine ⟨U,hx,m,s,setGerm_eq.mpr ?_⟩
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact (zeros_iff (R := R) s hy).trans (he ⟨y,hy⟩).symm

theorem analytic_all : AnalyticSubset R A ↔ ∀ x, Analytic R x (setGerm R x A) :=
  ⟨analytic_germ,fun h x ↦ equations_iff.mp (h x)⟩

theorem Analytic.near (ha : Analytic R x (setGerm R x A)) :
    ∀ᶠ y in 𝓝 x, Analytic R y (setGerm R y A) := by
  obtain ⟨U,hx,n,s,hs⟩ := equations_iff.mp ha
  exact (U.isOpen.eventually_mem hx).mono fun _ hy ↦ equations_iff.mpr ⟨U,hy,n,s,hs⟩

theorem Analytic.preimage {E : Set T.space} (i : R ⟶ T)
    (ha : Analytic T (i.val.base x) (setGerm T (i.val.base x) E)) :
    Analytic R x (setGerm R x (i.val.base ⁻¹' E)) := by
  obtain ⟨U,hx,m,s,he⟩ := equations_iff.mp ha
  refine equations_iff.mpr ⟨(Opens.map i.val.base).obj U,hx,m,fun j ↦ i.val.c.app (op U) (s j),
    fun y ↦ ?_⟩
  exact (he ⟨i.val.base y.val,y.property⟩).trans
    (forall_congr' fun j ↦ iff_of_eq (congrArg (· = 0)
      (LocRingSpC.remark_3_95 i y (s j)).symm))

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
