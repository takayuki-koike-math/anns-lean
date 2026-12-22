module

public import ANNS.ChapterIII.StrictTestFactor

/-! # ANNS III.2.71–72. Principal stalks in reduced complex spaces with dense unit locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}

theorem regular_generator (h : IsComplexSpace R) (hr : Reduced R)
    (hd : Dense I.supportᶜ) {s : Sections R.space U} (he : Generates I s) :
    Regular R s := by
  have hs (y : U) (hy : y.val ∈ I.supportᶜ) : R.value y s ≠ 0 := by
    have hh := (he y).symm.trans (I.off_support hy)
    have hu := Ideal.span_singleton_eq_top.mp hh
    exact (R.value_eq_zero y s).not.mpr (fun hv => hv hu)
  intro p
  have := hr p.val
  have kill (b : LocalRing R p.val) (hb : b * germAt R p.property s = 0) : b = 0 := by
    have k := Along.cancel_dense (b := b) h hd.closure_eq p.property hs
      (by rw [hb]; exact Ideal.zero_mem _)
    rw [← Reduction.nil_eq h,Reduction.mem_nil] at k
    exact k.eq_zero
  exact ⟨fun b hb => kill b ((mul_comm _ _).trans hb),kill⟩

theorem invertible_reduced (h : IsComplexSpace R) (hr : Reduced R)
    (hf : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ)
    (hp : ∀ p : R.space, (I.atPoint p).IsPrincipal) :
    Modules.Invertible I.asModule := by
  apply invertible_iff_local.mpr
  intro p
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp (hp p)
  obtain ⟨U,hu,s,_,hs⟩ := LocalEquation.neighborhood (I.finite_iff.mp hf p)
    (show I.atPoint p = Ideal.span {a} from ha)
  exact ⟨U,hu,s,regular_generator h hr hd hs,hs⟩

theorem invertible_on_reduced (f : T ⟶ R) (h : IsComplexSpace T) (hr : Reduced T)
    (hi : Modules.Invertible I.asModule) (hd : Dense (f.val.base ⁻¹' I.supportᶜ)) :
    Modules.Invertible (extendIdeal f I).asModule := by
  apply invertible_iff_local.mpr
  intro y
  obtain ⟨U,hy,s,_,hg⟩ := invertible_iff_local.mp hi (f.val.base y)
  have he : Generates (extendIdeal f I) (Pullback.read f (U := U) le_rfl s) := by
    intro p
    rw [germ_read,extended_stalk,hg ⟨_,p.property⟩,Ideal.map_span,Set.image_singleton]
  exact ⟨_,hy,_,regular_generator h hr (by rw [extend_support]; exact hd) he,he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
