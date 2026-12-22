module

public import ANNS.ChapterIII.SurfaceLocusUpper

/-! # ANNS III.2.71–72. A divisibility relation valid off an analytic subset -/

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

theorem product_near (hu : x ∈ U) (hv : x ∈ V)
    {f : Sections R.space U} {g : Sections R.space V}
    (he : germAt R hu f * germAt R hv g ^ n ∈ I.atPoint x) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ U) (hz : y ∈ V),
      germAt R hy f * germAt R hz g ^ n ∈ I.atPoint y := by
  let E := U ⊓ V
  have he' : x ∈ E := ⟨hu,hv⟩
  let r := cut (show E ≤ U from inf_le_left) f * cut (show E ≤ V from inf_le_right) g ^ n
  have eq {y : R.space} (h : y ∈ E) :
      germAt R h r = germAt R h.1 f * germAt R h.2 g ^ n := by
    dsimp only [r]
    rw [map_mul,map_pow,germ_cut,germ_cut]
  filter_upwards [StalkComparison.nearby I (s := r) he' (by rwa [eq])] with y hy
  intro h h'
  rw [← eq (show y ∈ E from ⟨h,h'⟩)]
  exact hy _

omit [IsLocalRing A] in
theorem cancel_unit {z u : A} (hu : IsUnit u) (he : z * u ∈ Q) : z ∈ Q := by
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  simpa only [mul_assoc,hr,mul_one] using Q.mul_mem_right r he

theorem lower_near (h : IsComplexSpace R) (hw : AnalyticSubset R W)
    {f : Sections R.space U} (hu : x ∈ U)
    (he : ∀ b ∈ (vanishing R W).atPoint x, ∃ n : ℕ, germAt R hu f * b ^ n ∈ I.atPoint x) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, y ∉ W → germAt R hy f ∈ I.atPoint y := by
  obtain ⟨D,hd,n,s,_,hs⟩ := common_generators h hw x
  have hb (i : Fin n) : ∃ k : ℕ, germAt R hu f * germAt R hd (s i) ^ k ∈ I.atPoint x :=
    he _ ((hs x hd).ge (Ideal.subset_span (mem_range_self i)))
  choose k hk using hb
  filter_upwards [D.isOpen.eventually_mem hd,
    eventually_all.mpr fun i => product_near hu hd (hk i)] with y hy ha
  intro hv hn
  have ht := (vanishing R W).off_support (x := y) (by rwa [support_vanishing hw])
  by_contra hnot
  apply (maximalIdeal.isMaximal (LocalRing R y)).ne_top
  apply top_unique
  rw [← ht,hs y hy,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact (show ¬ IsUnit (germAt R hy (s i)) from
    fun he' => hnot (cancel_unit (he'.pow _) (ha i hv hy)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
