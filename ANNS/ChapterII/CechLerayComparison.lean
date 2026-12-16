module

public import ANNS.ChapterII.CechComparisonKernel
public import ANNS.ChapterII.CechDerivedBoundary

/-! # ANNS II.3.79(ii). Leray's theorem in all degrees for the actual comparison morphism -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

variable {T : ShortComplex (AbSheaf X)}

theorem leray_inj_step (h : T.ShortExact) [Injective T.X₂] (hl : Leray T.X₁ U)
    (ih : Function.Injective (kappa T.X₃ n hl.1)) :
    Function.Injective (kappa T.X₁ (n+1) hl.1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨b,hb,he⟩ := shift_kernel h hl.1 a ha hz
  have hw := ih (he.trans (map_zero _).symm)
  cases n with
  | zero => exact cancel_primitive h a ha b hb (cl_zero_degree hl.1 _ _ hw)
  | succ n =>
    obtain ⟨t,ht⟩ := (cl_zero_iff _ _).mp hw
    obtain ⟨c,hc⟩ := exists_lift h hl n t
    change cm U T.g n c = t at hc
    exact cancel_lift h a ha b hb c (by rw [hc,ht])

theorem leray_surj_step (h : T.ShortExact) [Injective T.X₂] (hl : Leray T.X₁ U)
    (ih : Function.Surjective (kappa T.X₃ n hl.1)) :
    Function.Surjective (kappa T.X₁ (n+1) hl.1) := by
  intro y
  obtain ⟨w,rfl⟩ := connectingS_surj h n y
  obtain ⟨z,rfl⟩ := ih w
  exact ⟨connecting h hl n z,boundary_compare h hl n z⟩

theorem leray_bijective (hl : Leray F U) (n : ℕ) : Function.Bijective (kappa F n hl.1) := by
  induction n generalizing F with
  | zero => exact bijective_zero F hl.1
  | succ n ih =>
    have ih' := ih (leray_shift (seq F) hl)
    exact ⟨leray_inj_step (seq F) hl ih'.1,leray_surj_step (seq F) hl ih'.2⟩

theorem theorem_3_79_ii (hl : Leray F U) (n : ℕ) : IsIso (comparison F n hl.1) := by
  have h := leray_bijective hl n
  have : Mono (comparison F n hl.1) := (AddCommGrpCat.mono_iff_injective _).mpr h.1
  have : Epi (comparison F n hl.1) := (AddCommGrpCat.epi_iff_surjective _).mpr h.2
  exact isIso_of_mono_of_epi _

def lerayIso (hl : Leray F U) (n : ℕ) : group F.obj n U ≅ AddCommGrpCat.of (Hs F n) :=
  have := theorem_3_79_ii hl n
  asIso (comparison F n hl.1)

theorem degree_one_inj (F : AbSheaf X) (hu : iSup U = ⊤) :
    Function.Injective (kappa F 1 hu) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨b,hb,he⟩ := shift_kernel (seq F) hu a ha hz
  have hw := (bijective_zero (row F).X₃ hu).1 (he.trans (map_zero _).symm)
  exact cancel_primitive (seq F) a ha b hb (cl_zero_degree hu _ _ hw)

end Comparison

end OrderedCech

end ANNS.ChapterII
