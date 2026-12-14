module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Two-term projective resolutions for ANNS I.5

An explicit resolution attached to a short exact sequence whose first two terms
are projective. This is a genuine mathlib `ProjectiveResolution`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace ANNS.TwoTermResolution

variable {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C)

/-- The two nonzero objects of the resolution. -/
def objects : ℕ → C
  | 0 => S.X₂
  | 1 => S.X₁
  | _ + 2 => 0

/-- The only potentially nonzero differential is the first map of the sequence. -/
def differential : (n : ℕ) → objects S (n + 1) ⟶ objects S n
  | 0 => S.f
  | _ + 1 => 0

/-- The complex `… → 0 → S.X₁ → S.X₂`. -/
def complex : ChainComplex C ℕ :=
  ChainComplex.of (objects S) (differential S)
    (by intro n; cases n <;> exact zero_comp)

/-- The differential in adjacent degrees. -/
@[simp] theorem complex_d_succ (n : ℕ) :
    (complex S).d (n + 1) n = differential S n :=
  ChainComplex.of_d _ _ n

/-- Exactness in positive degrees follows from injectivity of the first map. -/
theorem exactAt_succ (hS : S.ShortExact) (n : ℕ) : (complex S).ExactAt (n + 1) := by
  have := hS.mono_f
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  cases n with
  | zero =>
    apply (ShortComplex.exact_iff_mono _ (by
      change (complex S).d (1 + 1) 1 = 0
      rw [complex_d_succ]; rfl)).2
    change Mono ((complex S).d (0 + 1) 0)
    rw [complex_d_succ]
    exact hS.mono_f
  | succ n =>
    apply ShortComplex.exact_of_isZero_X₂
    change IsZero (0 : C)
    exact isZero_zero C

set_option backward.isDefEq.respectTransparency false in
/-- The two-term projective resolution, with its augmentation to the quotient. -/
def resolution (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂] :
    ProjectiveResolution S.X₃ where
  complex := complex S
  projective n := by
    rcases n with _ | _ | n
    · change Projective S.X₂; infer_instance
    · change Projective S.X₁; infer_instance
    · change Projective (0 : C); infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨S.g, by
    change (complex S).d (0 + 1) 0 ≫ S.g = 0
    rw [complex_d_succ]
    exact S.zero⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hS.exact, hS.epi_g⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [differential]) (by simp)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact exactAt_succ S hS n
      · apply ChainComplex.exactAt_succ_single_obj⟩

set_option backward.isDefEq.respectTransparency false in
/-- Any additive functor computes its first left derived object as the kernel
of the map obtained from a two-term projective resolution. -/
def firstLeftDerivedIsoKernel [HasProjectiveResolutions C]
    {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂] :
    (F.leftDerived 1).obj S.X₃ ≅ kernel (F.map S.f) := by
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex S)
  let T := ShortComplex.mk (0 : F.obj (0 : C) ⟶ F.obj S.X₁) (F.map S.f) (zero_comp)
  have e : K.sc' 2 1 0 ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [K, T, differential]) (by simp [K, T, differential])
  exact (resolution S hS).isoLeftDerivedObj F 1 ≪≫
    K.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ ShortComplex.homologyMapIso e ≪≫
    (T.asIsoHomologyπ rfl).symm ≪≫ T.cyclesIsoKernel

end ANNS.TwoTermResolution
