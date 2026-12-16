module

public import ANNS.ChapterII.CechZeroComparison

/-! # ANNS Exercise II.3. Testing injectivity and failure of surjectivity on representatives -/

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

open HomologicalComplex

section
variable (K L : CochainComplex (ModuleCat.{u} ℤ) ℕ)

theorem kernel_one (x : K.X 1) : K.d 1 2 x = 0 ↔ ∃ z, K.iCycles 1 z = x := by
  constructor
  · have h := ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (K.iCycles_d 1 2)) (K.cyclesIsKernel 1 2 (by simp))
    exact (ShortComplex.moduleCat_exact_iff _).mp h x
  · rintro ⟨z,rfl⟩
    exact ConcreteCategory.congr_hom (K.iCycles_d 1 2) z

theorem zero_one (z : K.cycles 1) :
    K.homologyπ 1 z = 0 ↔ ∃ b : K.X 0, K.d 0 1 b = K.iCycles 1 z := by
  constructor
  · intro hz
    have h := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ 0 1)) (K.homologyIsCokernel 0 1 (by simp))
    obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp h z hz
    exact ⟨b,(ConcreteCategory.congr_hom (K.toCycles_i 0 1) b).symm.trans (congrArg _ hb)⟩
  · rintro ⟨b,hb⟩
    have he := (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
      ((ConcreteCategory.congr_hom (K.toCycles_i 0 1) b).trans hb)
    rw [← he]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b

theorem injective_one (φ : K ⟶ L)
    (descent : ∀ x : K.X 1, K.d 1 2 x = 0 →
      (∃ b : L.X 0, L.d 0 1 b = φ.f 1 x) → ∃ a : K.X 0, K.d 0 1 a = x) :
    Function.Injective (homologyMap φ 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 1)).mp inferInstance a
  have h := ConcreteCategory.congr_hom (homologyπ_naturality φ 1) z
  have hz : L.homologyπ 1 (cyclesMap φ 1 z) = 0 := h.symm.trans ha
  obtain ⟨b,hb⟩ := (zero_one L _).mp hz
  apply (zero_one K _).mpr
  apply descent _ ((kernel_one K _).mpr ⟨z,rfl⟩)
  exact ⟨b,hb.trans (ConcreteCategory.congr_hom (cyclesMap_i φ 1) z)⟩

theorem nontrivial_one (x : K.X 1) (hx : K.d 1 2 x = 0)
    (h : ¬ ∃ b : K.X 0, K.d 0 1 b = x) : ∃ z : K.homology 1, z ≠ 0 := by
  obtain ⟨z,rfl⟩ := (kernel_one K x).mp hx
  exact ⟨K.homologyπ 1 z,mt (zero_one K z).mp h⟩

end

end OrderedCech

end ANNS.ChapterII
