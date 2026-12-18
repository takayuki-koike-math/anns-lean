module

public import ANNS.ChapterIII.LocalComparisonIso
public import ANNS.ChapterIII.IdealGenerators
public import ANNS.ChapterIII.OpenModelPoint

/-! # ANNS III.2.52. Spreading a stalk inclusion for a finitely generated sheaf of ideals -/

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

namespace StalkComparison

variable (J K : DefiningIdeal R)

theorem nearby {s : Sections R.space U} (hx : x ∈ U) (hs : germAt R hx s ∈ K.atPoint x) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, germAt R hy s ∈ K.atPoint y := by
  obtain ⟨V,i,hv,h⟩ := (K.germ_mem_iff hx s).mp hs
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  intro hu
  exact (K.germ_mem_iff hu s).mpr ⟨V,i,hy,h⟩

theorem le_near (hj : J.FiniteAt x) (he : J.atPoint x ≤ K.atPoint x) :
    ∀ᶠ y in 𝓝 x, J.atPoint y ≤ K.atPoint y := by
  obtain ⟨V,hx,d,s,hs⟩ := hj
  rw [hs x hx,generatedAt,Ideal.span_le] at he
  have h (i : Fin d) := nearby K (s := s i) hx (he (Set.mem_range_self i))
  filter_upwards [V.isOpen.mem_nhds hx,eventually_all.mpr h] with y hy hy'
  rw [hs y hy,generatedAt,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact hy' i hy

theorem eq_near (hj : J.FiniteAt x) (hk : K.FiniteAt x) (he : J.atPoint x = K.atPoint x) :
    ∀ᶠ y in 𝓝 x, J.atPoint y = K.atPoint y :=
  ((le_near J K hj he.le).and (le_near K J hk he.ge)).mono fun _ hy ↦
    le_antisymm hy.1 hy.2

end StalkComparison

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
