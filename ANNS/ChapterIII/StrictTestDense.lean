module

public import ANNS.ChapterIII.StrictTestAnnihilator

/-! # ANNS III.2.71–72. The complement of an invertible ideal detects sections -/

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

/-- This is stronger than density of the complement. -/
theorem detect (h : IsComplexSpace R) (hi : Modules.Invertible I.asModule)
    (s : Sections R.space U) (off : ∀ y : U, y.val ∉ I.support → germAt R y.property s = 0)
    (hx : x ∈ U) : germAt R hx s = 0 := by
  obtain ⟨V,hv,a,hr,he⟩ := IdealFrame.local_generator hi x
  have step (y : R.space) (hy : y ∈ U) (hv' : y ∈ V) (hn : R.value ⟨y,hv'⟩ a ≠ 0) :
      germAt R hy s = 0 := by
    apply off ⟨y,hy⟩
    intro hc
    have hm := IsLocalRing.le_maximalIdeal ((I.mem_support).mp hc)
    apply hn
    apply (R.value_eq_zero ⟨y,hv'⟩ a).mpr
    apply hm
    rw [he ⟨y,hv'⟩]
    exact Ideal.subset_span (mem_singleton _)
  obtain ⟨n,hn⟩ := annihilated h hx hv step
  exact (pow_mem (hr ⟨x,hv⟩) n).1 _ hn

theorem dense (h : IsComplexSpace R) (hi : Modules.Invertible I.asModule) :
    Dense I.supportᶜ := by
  apply dense_iff_inter_open.mpr
  rintro W hw ⟨x,hx⟩
  by_contra hn
  let U : Opens R.space := ⟨W,hw⟩
  have he : germAt R (U := U) (x := x) hx 1 = 0 :=
    detect (U := U) (x := x) h hi 1 (fun y hy => (hn ⟨y.val,y.property,hy⟩).elim) hx
  rw [map_one] at he
  exact one_ne_zero he

theorem detect_germ (h : IsComplexSpace R) (hi : Modules.Invertible I.asModule)
    {s : Sections R.space U} (hx : x ∈ U)
    (off : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, y ∉ I.support → germAt R hy s = 0) :
    germAt R hx s = 0 := by
  obtain ⟨V,hv,ho,hx'⟩ := mem_nhds_iff.mp off
  let D : Opens R.space := U ⊓ ⟨V,ho⟩
  let j : D ⟶ U := homOfLE inf_le_left
  have e := detect (U := D) (x := x) h hi (R.space.presheaf.map j.op s)
    (fun y hy => by rw [germAt_res]; exact hv y.property.2 _ hy) (show x ∈ D from ⟨hx,hx'⟩)
  rwa [germAt_res] at e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
