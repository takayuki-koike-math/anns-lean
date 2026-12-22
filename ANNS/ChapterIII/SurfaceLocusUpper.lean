module

public import ANNS.ChapterIII.SurfaceChartResult

/-! # ANNS III.2.71–72. Openness of the principal locus for finite ideals -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates Cartier Cartier.Pullback LocalEquation
open QuotientCoherence (germAt)
open IsLocalRing PointBlowup PointPrincipal
open scoped ENat
open ANNS.ChapterIII.Coherence
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {n m k : ℕ} {I : DefiningIdeal R} {x : R.space} {W : Set R.space}
    {U V : Opens R.space} {Q : Ideal A} {J : Ideal B}

/-- Points where the ideal needs at least two generators. -/
def bad (I : DefiningIdeal R) : Set R.space :=
  {x | ¬ (I.atPoint x).IsPrincipal}

theorem bad_support (I : DefiningIdeal R) : bad I ⊆ I.support := by
  intro z hz
  by_contra h
  apply hz
  rw [I.off_support h]
  infer_instance

theorem bad_closed (hi : LocallyFinitelyGenerated I.asModule) : IsClosed (bad I) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr ?_
  intro z hz
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp
    (not_not.mp (show ¬ ¬(I.atPoint z).IsPrincipal from hz))
  obtain ⟨D,hd,_,_,he⟩ := LocalEquation.neighborhood (I.finite_iff.mp hi z) (f := a) ha
  filter_upwards [D.isOpen.eventually_mem hd] with w hw
  exact fun h => h ⟨⟨_,he ⟨w,hw⟩⟩⟩

theorem upper_near (hi : I.FiniteAt x) {f : Sections R.space U} (hu : x ∈ U)
    (he : I.atPoint x ≤ Ideal.span {germAt R hu f}) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, I.atPoint y ≤ Ideal.span {germAt R hy f} := by
  obtain ⟨D,hd,n,s,hs⟩ := hi
  have hdv (i : Fin n) : germAt R hu f ∣ germAt R hd (s i) :=
    Ideal.mem_span_singleton.mp (he ((hs x hd).ge (Ideal.subset_span (mem_range_self i))))
  filter_upwards [D.isOpen.eventually_mem hd,
    eventually_all.mpr fun i => dvd_near hu hd (hdv i)] with y hy hg
  intro h
  rw [hs y hy,generatedAt,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact Ideal.mem_span_singleton.mpr (hg i h hy)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
