module

public import Oka.HorseshoeZero

/-! Injective horseshoe lemma in an abelian category, with given resolutions of both ends. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}
variable {I : InjectiveResolution S.X₁} {J : InjectiveResolution S.X₃}
variable (T : Twist S I J)


open HomologicalComplex

theorem positive_zero (L : InjectiveResolution A) (n : ℕ) :
    IsZero (L.cocomplex.homology (n+1)) := by
  rw [← exactAt_iff_isZero_homology,exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  exact L.exact_succ n

theorem middle_exact (n : ℕ) : (middle T).ExactAt (n+1) := by
  rw [exactAt_iff_isZero_homology]
  exact ((row_exact T).homology_exact₂ (n+1)).isZero_X₂
    ((positive_zero I n).eq_of_src _ _) ((positive_zero J n).eq_of_tgt _ _)

def resolution (h : S.ShortExact) : InjectiveResolution S.X₂ where
  cocomplex := middle T
  injective n := inferInstanceAs (Injective (I.cocomplex.X n ⊞ J.cocomplex.X n))
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨middleAug T,middleAug_d T⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 (initial_exact T h)
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [initial]) (by simp [initial])
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact middle_exact T n
      · apply CochainComplex.exactAt_succ_single_obj⟩

@[simp] theorem resolution_aug (h : S.ShortExact) : (resolution T h).ι.f 0 = middleAug T :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem horseshoe (h : S.ShortExact)
    (I : InjectiveResolution S.X₁) (J : InjectiveResolution S.X₃) :
    ∃ (K : InjectiveResolution S.X₂) (a : I.cocomplex ⟶ K.cocomplex)
      (b : K.cocomplex ⟶ J.cocomplex) (w : a ≫ b = 0),
      I.ι.f 0 ≫ a.f 0 = S.f ≫ K.ι.f 0 ∧ K.ι.f 0 ≫ b.f 0 = S.g ≫ J.ι.f 0 ∧
        ∀ n : ℕ, Nonempty (((ShortComplex.mk a b w).map
          (eval C (ComplexShape.up ℕ) n)).Splitting) := by
  obtain ⟨T⟩ := twist h I J
  refine ⟨resolution T h,left T,right T,(row T).zero,?_,?_,fun n => ⟨splitting T n⟩⟩
  · rw [resolution_aug]
    exact (left_aug T).symm
  · rw [resolution_aug]
    exact right_aug T

end Oka.Grauert.Horseshoe
