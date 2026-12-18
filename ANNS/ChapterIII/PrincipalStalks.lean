module

public import ANNS.ChapterIII.LogResolution
public import ANNS.ChapterIII.RegularGermLocus
public import ANNS.ChapterIII.PrincipalNearby

/-! # ANNS III.2.74. An invertibility test on a manifold using only finite generation, thin support and principal stalks. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}

theorem stalk_ne_bot (hd : Dense I.supportᶜ) (hf : I.FiniteAt x) : I.atPoint x ≠ ⊥ := by
  intro he
  have hs := generates_near hf (f := (0 : Sections R.space ⊤)) trivial (by
    rw [he,map_zero,eq_comm,Ideal.span_singleton_eq_bot])
  obtain ⟨p,hp,ht⟩ := hd.inter_nhds_nonempty hs
  have h := ht trivial
  rw [map_zero,I.off_support hp] at h
  exact top_ne_bot (h.trans (Ideal.span_singleton_eq_bot.mpr rfl))

theorem invertible_of_principal_stalks (h : IsComplexManifold R)
    (hf : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ)
    (hp : ∀ p : R.space, (I.atPoint p).IsPrincipal) :
    Modules.Invertible I.asModule := by
  apply invertible_iff_local.mpr
  intro p
  have hu := I.finite_iff.mp hf p
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp (hp p)
  change I.atPoint p = Ideal.span {a} at ha
  have := ((corollary_2_5 h).2 p).2.1
  have hn : a ≠ 0 := fun e ↦ stalk_ne_bot hd hu (ha.trans (Ideal.span_singleton_eq_bot.mpr e))
  obtain ⟨V,hv,s,he,hs⟩ := LocalEquation.neighborhood hu ha
  obtain ⟨W,i,hw,hr⟩ := Fractions.regular_near (example_2_31_i h).coherent hv
    (a := s) (mem_nonZeroDivisors_of_ne_zero (he.symm ▸ hn))
  exact ⟨W,hw,_,hr,hs.cut_section i⟩

theorem principal_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {J : Ideal A} (h : J.IsPrincipal) : (Ideal.map f J).IsPrincipal := by
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp h
  change J = Ideal.span {a} at ha
  rw [ha,Ideal.map_span,image_singleton]
  exact ⟨⟨f a,rfl⟩⟩

theorem principal_extended (φ : T ⟶ R) (p : T.space)
    (h : (I.atPoint (φ.val.base p)).IsPrincipal) : ((extendIdeal φ I).atPoint p).IsPrincipal := by
  rw [extended_stalk]
  exact principal_map _ h

theorem principal_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (p : T.space) :
    ((extendIdeal i I).atPoint p).IsPrincipal ↔ (I.atPoint (i.val.base p)).IsPrincipal := by
  refine ⟨fun h ↦ ?_,principal_extended i p⟩
  let e := openStalk i p
  have ht := principal_map e.symm.toRingHom h
  rw [extended_stalk,Ideal.map_map] at ht
  have he : e.symm.toRingHom.comp (sharp i p) = RingHom.id _ :=
    RingHom.ext (fun t ↦ e.symm_apply_apply t)
  rwa [he,Ideal.map_id] at ht

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
