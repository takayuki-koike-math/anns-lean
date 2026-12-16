module

public import ANNS.ChapterII.CechCalculus

/-! # ANNS II.3.79. Dimension shifting in abelian sheaves using the Ext long exact sequence -/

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

theorem enough (X : TopCat.{u}) : EnoughInjectives (AbSheaf X) :=
  IsGrothendieckAbelian.enoughInjectives

attribute [local instance] enough

abbrev row (F : AbSheaf X) : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

instance inj (F : AbSheaf X) : Injective (row F).X₂ :=
  inferInstanceAs (Injective (Injective.under F))

theorem seq (F : AbSheaf X) : (row F).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ ?_) ?_ ?_
  · exact cokernelIsCokernel (Injective.ι F)
  · exact inferInstanceAs (Mono (Injective.ι F))
  · exact inferInstanceAs (Epi (cokernel.π (Injective.ι F)))

variable {T R : ShortComplex (AbSheaf X)}

theorem extend (h : T.ShortExact) (R : ShortComplex (AbSheaf X))
    [Injective R.X₂] (u : T.X₁ ⟶ R.X₁) : ∃ φ : T ⟶ R, φ.τ₁ = u := by
  have := h.mono_f
  have := h.epi_g
  let v := Injective.factorThru (u ≫ R.f) T.f
  have hv : T.f ≫ v = u ≫ R.f := Injective.comp_factorThru _ _
  have he : T.f ≫ v ≫ R.g = 0 := by rw [← Category.assoc,hv,Category.assoc,R.zero,comp_zero]
  exact ⟨ShortComplex.homMk u v (h.exact.desc _ he) hv.symm (h.exact.g_desc _ he).symm,rfl⟩

abbrev connectingS (h : T.ShortExact) (n : ℕ) : Hs T.X₃ n →+ Hs T.X₁ (n+1) :=
  Sheaf.H.δ h n (n+1) rfl

theorem connectingS_surj (h : T.ShortExact) [Injective T.X₂] (n : ℕ) :
    Function.Surjective (connectingS h n) := by
  intro x
  exact Sheaf.H.longSequence_exact₁ h x (Subsingleton.elim _ _) rfl

private theorem zero_apply {S : ShortComplex AddCommGrpCat.{u}} (_ : S.Exact) (z : S.X₁) :
    S.g (S.f z) = 0 := ConcreteCategory.congr_hom S.zero z

theorem connectingS_zero (h : T.ShortExact) (z : Hs T.X₂ n) :
    connectingS h n (Sheaf.H.map T.g n z) = 0 := by
  have he := Sheaf.H.longSequence_exact₃'.{u} h n (n+1) rfl
  exact zero_apply he z

theorem connectingS_kernel (h : T.ShortExact) (z : Hs T.X₃ n) (hz : connectingS h n z = 0) :
    ∃ y : Hs T.X₂ n, Sheaf.H.map T.g n y = z :=
  Sheaf.H.longSequence_exact₃ h z rfl hz

theorem map_id (z : Hs F n) : Sheaf.H.map (𝟙 F) n z = z :=
  Ext.comp_mk₀_id z

theorem leray_shift (h : T.ShortExact) [Injective T.X₂] (hl : Leray T.X₁ U) :
    Leray T.X₃ U := by
  refine ⟨hl.1,?_⟩
  intro p t ht n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply subsingleton_of_forall_eq 0
  intro z
  let B := generator (meet U t)
  have hs : Subsingleton (Ext.{u} B T.X₁ (n+2)) := hl.2 p t ht (n+2) (Nat.succ_pos _)
  obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₃ B h (n₀ := n+1) z (n₁ := n+2)
    rfl (Subsingleton.elim _ _)
  have e : y = 0 := Ext.eq_zero_of_injective y
  rw [e,Ext.zero_comp] at hy
  exact hy.symm

end Comparison

end OrderedCech

end ANNS.ChapterII
