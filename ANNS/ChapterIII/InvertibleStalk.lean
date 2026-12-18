module

public import ANNS.ChapterIII.InvertibleGenerator

/-! # ANNS III.2.71. An invertible ideal has local equations which are non-zero-divisors, including on nonreduced spaces. -/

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

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open LocalEquation Fractions Twist Along
open scoped nonZeroDivisors

namespace IdealFrame

open ANNS.ChapterII.Ringed.Descent Descent.Frame

variable (e : Frame (X := R.space.toRingedSpace) I.asModule U)

theorem regular : Regular R (equation e) := by
  intro p
  suffices h : ∀ z, germAt R p.property (equation e) * z = 0 → z = 0 by
    exact mem_nonZeroDivisors_iff.mpr ⟨h,fun z hz ↦ h z ((mul_comm _ _).trans hz)⟩
  intro z hz
  obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
  let W := U ⊓ V
  have hw : p.val ∈ W := ⟨p.property,hv⟩
  let f := cut (show W ≤ U from inf_le_left) (equation e)
  let g := cut (show W ≤ V from inf_le_right) s
  have h : germAt R hw (f * g) = germAt R hw 0 := by
    unfold f g
    rw [map_mul,LocalEquation.germ_cut,LocalEquation.germ_cut,map_zero]
    exact hz
  obtain ⟨Z,hz',i,j,he⟩ := R.space.presheaf.germ_eq p.val hw hw (f*g) 0 h
  change cut i.le (f*g) = cut j.le 0 at he
  unfold f at he
  rw [map_mul,cut_cut,map_zero] at he
  have hh := congrArg (germAt R hz') (cancel e _ _ he)
  unfold g at hh
  rw [LocalEquation.germ_cut,LocalEquation.germ_cut,map_zero] at hh
  exact hh

theorem generates : Generates I (equation e) := by
  intro p
  apply le_antisymm _ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (I.germ_mem p.property (equation_mem e))))
  intro z hz
  obtain ⟨V,hv,s,hs,rfl⟩ := (I.mem_atPoint z).mp hz
  have hw : p.val ∈ U ⊓ V := ⟨p.property,hv⟩
  have hd := divides e (V := U ⊓ V) inf_le_left (cut inf_le_right s)
    (I.res_mem (homOfLE inf_le_right) hs)
  have hg := map_dvd (germAt R hw) hd
  rw [LocalEquation.germ_cut,LocalEquation.germ_cut] at hg
  exact Ideal.mem_span_singleton.mpr hg

theorem local_generator (hi : Modules.Invertible I.asModule) (p : R.space) :
    ∃ U : Opens R.space, p ∈ U ∧ ∃ s : Sections R.space U, Regular R s ∧ Generates I s := by
  obtain ⟨c⟩ := Framing.frames_iff.mpr hi
  obtain ⟨i,hi'⟩ := Opens.mem_iSup.mp (c.total.ge (show p ∈ (⊤ : Opens R.space) from trivial))
  exact ⟨_,hi',_,regular (c.frame i),generates (c.frame i)⟩

end IdealFrame

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
