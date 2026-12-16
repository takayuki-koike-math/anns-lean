module

public import ANNS.ChapterII.FlatChernConverse

/-! # ANNS II.3.86–88. Tensor powers on the original atlas and finite order in the line bundle group. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {ι κ : Type}
    {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

def powerData (c : Cocycle ι X G) (n : ℕ) : Cocycle ι X G where
  U := c.U
  isOpen_U := c.isOpen_U
  cover := c.cover
  transition i j x := c.transition i j x ^ n
  continuousOn_transition i j := (c.continuousOn_transition _ _).pow _
  cocycle i j k x hi hj hk := by rw [← mul_pow,c.cocycle i j k x hi hj hk]

theorem cl_nsmul {F : AbSheaf X} {U : ι → Opens X} {q : ℕ}
    (n : ℕ) (a : A F U q) (ha : d F U q a = 0) :
    cl (n • a) (by rw [map_nsmul,ha,smul_zero]) = n • cl a ha := by
  induction n with
  | zero =>
    rw [zero_smul ℕ (cl a ha),← sub_self (cl a ha),← cl_sub]
    exact cl_eq_mk _ _ _ _ (by rw [sub_self,zero_smul])
  | succ n ih =>
    rw [succ_nsmul (cl a ha) n,← ih,← cl_add]
    exact cl_eq_mk _ _ _ _ (succ_nsmul _ _)

theorem cech_power (c : Cocycle ι X G) (n : ℕ) :
    cech (powerData c n) = n • cech c := by
  have he : edges (powerData c n) = n • edges c := by
    funext t
    apply Subtype.ext
    funext x
    rfl
  unfold cech
  rw [← map_nsmul]
  have h : cl (edges (powerData c n)) (closed _) = n • cl (edges c) (closed _) := by
    rw [← cl_nsmul]
    exact cl_eq_mk _ _ _ _ he
  exact congrArg (leg (sheaf X G).obj 1 (total c)) h

def powerBundle (P : Presentation X ℂˣ ℂ) (n : ℕ) : Presentation X ℂˣ ℂ :=
  (Datum.mk P.Index (powerData P.atlas.cocycle n)).bundle ℂ

theorem bundleClass_power (P : Presentation X ℂˣ ℂ) (n : ℕ) :
    bundleClass (powerBundle P n) = n • bundleClass P := by
  apply (lineAddEquiv X).injective
  rw [map_nsmul]
  exact cech_power P.atlas.cocycle n

theorem torsion_iff_finite_order {A : Type*} [AddCommGroup A] (x : A) :
    x ∈ Submodule.torsion ℤ A ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  constructor
  · rintro ⟨k,hk⟩
    have hne := nonZeroDivisors.ne_zero k.property
    change (k : ℤ) • x = 0 at hk
    refine ⟨(k : ℤ).natAbs,Int.natAbs_pos.mpr hne,?_⟩
    rw [← natCast_zsmul]
    rcases le_total 0 (k : ℤ) with h|h
    · rwa [Int.natCast_natAbs,abs_of_nonneg h]
    · rw [Int.natCast_natAbs,abs_of_nonpos h,neg_zsmul,hk,neg_zero]
  · rintro ⟨n,hn,he⟩
    refine ⟨⟨n,mem_nonZeroDivisors_iff_ne_zero.mpr (by omega)⟩,?_⟩
    exact (natCast_zsmul x n).trans he

theorem power_trivial (P : Presentation X ℂˣ ℂ) (n : ℕ) :
    (powerBundle P n).atlas.Isomorphic (Transition.productAtlas X) ↔
      n • bundleClass P = 0 := by
  rw [← cech_zero_iff_product,← bundleClass_power,← (lineAddEquiv X).map_eq_zero_iff]
  rfl

theorem flat_iff_power [T2Space X] [ParacompactSpace X] (hX : LocallyContractibleSpace X)
    [Module.Finite ℤ (IntegralSingularHomology X 1)] (P : Presentation X ℂˣ ℂ) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, P.atlas.Isomorphic F.space.atlas) ↔
      ∃ n : ℕ, 0 < n ∧ (powerBundle P n).atlas.Isomorphic (Transition.productAtlas X) := by
  simp only [flat_iff_line_torsion hX,power_trivial]
  exact torsion_iff_finite_order _

end ANNS.ChapterII.ContinuousAtlas
