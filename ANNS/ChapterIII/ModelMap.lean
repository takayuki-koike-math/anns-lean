module

public import ANNS.ChapterIII.CoordinateExt
public import ANNS.ChapterIII.IntrinsicFunctions
public import ANNS.ChapterIII.ComplexOpen

/-! # ANNS III.2.34. A tuple of sections with values in an open domain gives a unique map -/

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

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

def tuple (s : Fin m → Sections R.space ⊤) (p : R.space) : H m :=
  fun i ↦ R.germValue p (globalGerm R p (s i))

variable (h : Modeled R) (s : Fin m → Sections R.space ⊤)

include h in
theorem tuple_good (p : R.space) : h.atlas.Good (tuple s) p :=
  good_pi.mpr fun i ↦ line_iff.mp ((h.functions (s i)).property p)

include h in
theorem tuple_continuous : Continuous (tuple s) :=
  continuous_iff_continuousAt.mpr fun p ↦ (tuple_good h s p).continuousAt

variable (hs : ∀ p, tuple s p ∈ Δ)

def toModel : R ⟶ model Δ :=
  h.identification.inv ≫ morphism (A := h.atlas) (B := domain Δ)
    (F := fun p ↦ ⟨tuple s p,hs p⟩) (fun p ↦ domain_target_iff.mpr (tuple_good h s p))

theorem toModel_base (p : R.space) :
    (toModel h s hs).val.base p = (⟨tuple s p,hs p⟩ : Δ) := rfl

theorem toModel_pull (i : Fin m) : pull (toModel h s hs) (coord Δ i) = s i := by
  apply (h.sections ⊤).injective
  exact Subtype.ext (funext fun p ↦ (base_coord (toModel h s hs) p.val i).symm)

include h in
theorem map_iff : (∃! f : R ⟶ model Δ, ∀ i, pull f (coord Δ i) = s i) ↔
    ∀ p, tuple s p ∈ Δ := by
  constructor
  · rintro ⟨f,hf,_⟩ p
    have e : tuple s p = (show Δ from f.val.base p).val := by
      funext i
      rw [tuple,← hf,← base_coord]
    rw [e]
    exact (show Δ from f.val.base p).property
  intro hs
  exact ⟨toModel h s hs,toModel_pull h s hs,fun g hg ↦ morphism_ext _ _ h.noetherian
    fun i ↦ (hg i).trans (toModel_pull h s hs i).symm⟩

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
