module

public import ANNS.ChapterIII.LocalDivision

/-! # ANNS III.2.60. One generator at a point suffices after shrinking a finite presentation -/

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

namespace LocalEquation

open AnalyticGeometry.Codimension

def Generates (J : DefiningIdeal R) {U : Opens R.space} (f : Sections R.space U) : Prop :=
  ∀ p : U, J.atPoint p.val = Ideal.span {germAt R p.property f}

variable {J : DefiningIdeal R}

theorem generates_near (hj : J.FiniteAt x) {f : Sections R.space U} (hu : x ∈ U)
    (he : J.atPoint x = Ideal.span {germAt R hu f}) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, J.atPoint y = Ideal.span {germAt R hy f} := by
  obtain ⟨V,hv,n,s,hs⟩ := hj
  have hf : germAt R hu f ∈ J.atPoint x := he.ge (Ideal.subset_span (mem_singleton _))
  have hd (i : Fin n) : germAt R hu f ∣ germAt R hv (s i) :=
    Ideal.mem_span_singleton.mp (he.le ((hs x hv).ge (Ideal.subset_span (Set.mem_range_self i))))
  filter_upwards [StalkComparison.nearby J hu hf,V.isOpen.mem_nhds hv,
    eventually_all.mpr fun i ↦ dvd_near hu hv (hd i)] with y hy hy' hg
  intro h
  refine le_antisymm ?_ (by rw [Ideal.span_singleton_le_iff_mem]; exact hy h)
  rw [hs y hy',generatedAt,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact Ideal.mem_span_singleton.mpr (hg i h hy')

theorem neighborhood (hj : J.FiniteAt x) {f : LocalRing R x}
    (he : J.atPoint x = Ideal.span {f}) :
    ∃ (U : Opens R.space) (hu : x ∈ U) (s : Sections R.space U),
      germAt R hu s = f ∧ Generates J s := by
  obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq f
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp
    ((V.isOpen.eventually_mem hv).and (generates_near hj (f := s) hv he))
  let U : Opens R.space := ⟨W,ho⟩
  let i : U ≤ V := fun _ h ↦ (hw h).1
  refine ⟨U,hx,cut i s,germ_cut i hx s,fun p ↦ ?_⟩
  rw [germ_cut]
  exact (hw p.property).2 _

theorem Generates.cut_section {f : Sections R.space U} (hf : Generates J f) (i : V ≤ U) :
    Generates J (cut i f) := by
  intro p
  rw [germ_cut]
  exact hf ⟨p.val,i p.property⟩

theorem Generates.mem {f : Sections R.space U} (hf : Generates J f) : f ∈ J.onOpen U :=
  (J.onOpen_iff _).mpr fun p ↦ (hf p).ge (Ideal.subset_span (mem_singleton _))

end LocalEquation

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
