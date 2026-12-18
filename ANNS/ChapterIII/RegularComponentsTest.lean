module

public import ANNS.ChapterIII.CoprimeLocus

/-! # ANNS III.2.64. Nonzero germ criterion on each connected component -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

theorem component_mem (h : IsComplexManifold R) (x : R.space) :
    connectedComponent x ∈ 𝓝 x := by
  let P := h.chart.patches x
  let := P.V.isOpen.locallyConnectedSpace
  let i : P.V → R.space := P.i.val.base
  have hc : Continuous i := P.i.val.base.hom.continuous
  have ho : IsOpenMap i := P.immersion.base_open.isOpenMap
  have hx : x ∈ i '' connectedComponent P.center :=
    ⟨_,mem_connectedComponent,P.atCenter⟩
  exact mem_of_superset ((ho _ isOpen_connectedComponent).mem_nhds hx)
    ((isPreconnected_connectedComponent.image i hc.continuousOn).subset_connectedComponent hx)

theorem nonzero_on_components (h : IsComplexManifold R) (F : Family R) :
    NonvanishingGerms F ↔ ∀ x : R.space, ∃ y ∈ connectedComponent x, y ∉ zeros F := by
  constructor
  · intro hn x
    by_contra! he
    exact hn x ((interior_zeros h).mp (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (component_mem h x) (fun y hy ↦ he y hy))))
  intro he x hx
  obtain ⟨y,hy,hn⟩ := he x
  have h0 := zero_on h isPreconnected_connectedComponent mem_connectedComponent hx y hy
  exact hn (interior_subset ((interior_zeros h).mpr h0))

theorem regular_section (h : IsComplexManifold R) (f : Sections R.space ⊤) :
    NonvanishingGerms (Family.ofSection R f) ↔
      ∀ x : R.space, ∃ y ∈ connectedComponent x, R.value (U := ⊤) ⟨y,trivial⟩ f ≠ 0 := by
  rw [nonzero_on_components h]
  have he (p : (⊤ : Opens R.space)) : p.val ∈ zeros (Family.ofSection R f) ↔ R.value p f = 0 :=
    value_zero_iff (fun _ ↦ Associated.refl _) p
  simp only [show ∀ y : R.space, y ∈ zeros (Family.ofSection R f) ↔
    R.value (U := ⊤) ⟨y,trivial⟩ f = 0 from fun y ↦ he ⟨y,trivial⟩]

theorem zero_divisor_of_section (h : IsComplexManifold R) (f : Sections R.space ⊤)
    (hf : ∀ x : R.space, ∃ y ∈ connectedComponent x, R.value (U := ⊤) ⟨y,trivial⟩ f ≠ 0) :
    ∃ L : Weil.Divisor R, Weil.Effective L ∧ (∀ P : PrimeSet R, L.val P = (ord R P.val f).toNat) ∧
      Weil.support L = {y | R.value (U := ⊤) ⟨y,trivial⟩ f = 0} := by
  have hn := (regular_section h f).mpr hf
  refine ⟨_,effective h hn,fun _ ↦ rfl,?_⟩
  rw [support]
  ext y
  exact value_zero_iff (f := f) (fun _ ↦ Associated.refl _) ⟨y,trivial⟩

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
