module

public import ANNS.ChapterIII.MinimalPrimeDimension

/-! # ANNS III.2.40. Intrinsic local and global dimension, formula (158) -/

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

namespace Dimension

open Branches
open scoped ENat

abbrev Value := WithBot ℕ∞

def localDim (R : LocRingSpC) (p : R.space) : Value := ringKrullDim (LocalRing R p)

def dim (R : LocRingSpC) : Value := ⨆ p, localDim R p

theorem formula_158 (R : LocRingSpC) (p : R.space) :
    localDim R p = ringKrullDim (LocalRing R p) := rfl

theorem nonneg (R : LocRingSpC) (p : R.space) : 0 ≤ localDim R p :=
  ringKrullDim_nonneg_of_nontrivial

theorem local_le (R : LocRingSpC) (p : R.space) : localDim R p ≤ dim R :=
  le_iSup (localDim R) p

theorem empty (R : LocRingSpC) [IsEmpty R.space] : dim R = ⊥ := by
  rw [dim,iSup_of_empty]

theorem dim_bot (R : LocRingSpC) : dim R = ⊥ ↔ IsEmpty R.space := by
  refine ⟨fun h ↦ ⟨fun p ↦ ?_⟩,fun _ ↦ empty R⟩
  have e := (nonneg R p).trans (local_le R p)
  rw [h] at e
  exact (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞))) e

theorem open_eq (f : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion f.val] (p : R.space) :
    localDim T (f.val.base p) = localDim R p :=
  ringKrullDim_eq_of_ringEquiv (openStalk f p)

theorem iso_eq (e : R ≅ T) (p : R.space) :
    localDim T (e.hom.val.base p) = localDim R p := by
  have : LocallyRingedSpace.IsOpenImmersion e.hom.val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (LocRingSpC.forget.mapIso e).hom)
  exact open_eq e.hom p

theorem iso_le (e : R ≅ T) : dim R ≤ dim T :=
  iSup_le fun p ↦ (iso_eq e p).symm.le.trans (local_le T _)

theorem dim_iso (e : R ≅ T) : dim R = dim T := le_antisymm (iso_le e) (iso_le e.symm)

theorem local_finite (h : IsComplexSpace R) (p : R.space) :
    ∃ n : ℕ, localDim R p = n := by
  have := h.noetherian p
  obtain ⟨n,e⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := IsLocalRing.maximalIdeal (LocalRing R p)))
  refine ⟨n,?_⟩
  rw [localDim,← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,← e]
  rfl

theorem closed_le (J : DefiningIdeal R) (p : J.base) :
    localDim J.object p ≤ localDim R p.val :=
  ringKrullDim_le_of_surjective (J.germRestrict p) (J.germRestrict_surjective p)

theorem closed_dim_le (J : DefiningIdeal R) : dim J.object ≤ dim R :=
  iSup_le fun p ↦ (closed_le J p).trans (local_le R _)

theorem definition_2_40 (h : IsComplexSpace R) :
    (∀ p, ∃ n : ℕ, localDim R p = n) ∧ (dim R = ⨆ p, localDim R p) ∧
      (dim R = ⊥ ↔ IsEmpty R.space) :=
  ⟨local_finite h,rfl,dim_bot R⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
