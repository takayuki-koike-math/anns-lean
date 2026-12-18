module

public import ANNS.ChapterIII.HolomorphicImage

/-! # ANNS III.2.64. An arbitrary meromorphic section is holomorphic exactly when all its values are holomorphic germs -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

theorem glue (f : M R U) (hl : ∀ p : U, ∃ (V : Opens R.space) (_ : p.val ∈ V) (i : V ≤ U)
    (a : Sections R.space V), incl R V a = res i f) :
    ∃! s : Sections R.space U, incl R U s = f := by
  choose V hv i a ha using hl
  have hcov : U ≤ iSup V := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hv _⟩
  have hc : TopCat.Presheaf.IsCompatible R.space.presheaf V a := by
    intro p q
    apply incl_injective R (V p ⊓ V q)
    change incl _ _ (cut inf_le_left (a p)) = incl _ _ (cut inf_le_right (a q))
    rw [← incl_cut,← incl_cut,ha,ha]
    rfl
  obtain ⟨s,hs,_⟩ := R.space.sheaf.existsUnique_gluing' V U (fun p ↦ homOfLE (i p)) hcov a hc
  have he : incl R U s = f := by
    apply ext
    intro p
    have hv' : cut (i p) s = a p := hs p
    have hh := (incl_cut (i p) s).trans ((congrArg (incl R (V p)) hv').trans (ha p))
    exact congrArg (atPoint R (U := V p) ⟨p.val,hv p⟩) hh
  exact ⟨s,he,fun t ht ↦ incl_injective R U (ht.trans he.symm)⟩

theorem holomorphic_iff (f : M R U) :
    Holomorphic f ↔ ∀ p : U, f.val p ∈ range (embed (LocalRing R p.val)) := by
  constructor
  · rintro ⟨a,rfl⟩ p
    exact ⟨germAt R p.property a,rfl⟩
  intro he
  apply ExistsUnique.exists
  apply glue
  intro p
  obtain ⟨V,hp,i,a,b,hb,hf⟩ := local_rep f p
  exact ⟨V,hp,i,holomorphic_quotient (res i f) (a := a) hb hf (fun y ↦ he ⟨_,i y.property⟩)⟩

theorem global_holomorphic (f : M R U)
    (he : ∀ p : U, f.val p ∈ range (embed (LocalRing R p.val))) :
    ∃! s : Sections R.space U, incl R U s = f := by
  obtain ⟨s,hs⟩ := (holomorphic_iff f).mpr he
  exact ⟨s,hs,fun t ht ↦ incl_injective R U (ht.trans hs.symm)⟩

theorem holomorphic_cut (i : V ≤ U) {f : M R U} (hf : Holomorphic f) :
    Holomorphic (res i f) := by
  obtain ⟨s,rfl⟩ := hf
  exact ⟨cut i s,(incl_cut i s).symm⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
