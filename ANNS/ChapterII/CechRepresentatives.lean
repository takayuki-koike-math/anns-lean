module

public import ANNS.ChapterII.GermAcyclic

/-! # ANNS II.3.79. Representatives and boundaries in all degrees -/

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

section
variable (K : CochainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)

theorem rep_surj (z : K.homology n) : ∃ (c : K.X n) (hc : K.d n (n+1) c = 0),
    classOf K n c hc = z := by
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance z
  refine ⟨K.iCycles n y,ConcreteCategory.congr_hom (K.iCycles_d n (n+1)) y,?_⟩
  unfold classOf
  apply congrArg (K.homologyπ n)
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles n))
  exact K.i_cyclesMk _ _ _ _

theorem rep_zero_iff (c : K.X (n+1)) (hc : K.d (n+1) (n+2) c = 0) :
    classOf K (n+1) c hc = 0 ↔ ∃ b, K.d n (n+1) b = c := by
  let z := K.cyclesMk (i := n+1) c (n+2) (by simp) hc
  have e : K.iCycles (n+1) z = c := K.i_cyclesMk _ _ _ _
  constructor
  · intro hz
    have h := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ n (n+1))) (K.homologyIsCokernel n (n+1) (by simp))
    obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp h z hz
    exact ⟨b,(ConcreteCategory.congr_hom (K.toCycles_i n (n+1)) b).symm.trans
      ((congrArg (K.iCycles (n+1)) hb).trans e)⟩
  · rintro ⟨b,hb⟩
    have he := (ModuleCat.mono_iff_injective (K.iCycles (n+1))).mp inferInstance
      ((ConcreteCategory.congr_hom (K.toCycles_i n (n+1)) b).trans (hb.trans e.symm))
    change K.homologyπ (n+1) z = 0
    rw [← he]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ n (n+1)) b

theorem rep_sub (a b : K.X n) (ha : K.d n (n+1) a = 0) (hb : K.d n (n+1) b = 0) :
    classOf K n (a-b) (by rw [map_sub,ha,hb,sub_self]) = classOf K n a ha - classOf K n b hb := by
  unfold classOf
  rw [← map_sub]
  apply congrArg (K.homologyπ n)
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles n))
  rw [map_sub]
  exact (K.i_cyclesMk _ _ _ _).trans
    (congrArg₂ (fun x y : K.X n ↦ x - y) (K.i_cyclesMk _ _ _ _) (K.i_cyclesMk _ _ _ _)).symm

theorem rep_map {L : CochainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L)
    (a : K.X n) (ha : K.d n (n+1) a = 0) (hb : L.d n (n+1) (f.f n a) = 0) :
    homologyMap f n (classOf K n a ha) = classOf L n (f.f n a) hb := by
  let z := K.cyclesMk (i := n) a (n+1) (by simp) ha
  refine (ConcreteCategory.congr_hom (homologyπ_naturality f n) z).trans ?_
  apply congrArg (L.homologyπ n)
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (L.iCycles n))
  exact (ConcreteCategory.congr_hom (cyclesMap_i f n) z).trans
    ((congrArg (f.f n) (K.i_cyclesMk _ _ _ _)).trans (L.i_cyclesMk _ _ _ _).symm)
end

end Comparison

end OrderedCech

end ANNS.ChapterII
