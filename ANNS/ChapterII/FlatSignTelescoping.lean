module

public import ANNS.ChapterII.FlatSignRows
public import ANNS.ChapterI.NativeCechRepresentatives

/-! # ANNS II.3.65, II.3.83 and A.1.5. Cancellation of internal terms in the total differential. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Descent

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open OrderedCech.Comparison NativeCechForms NativeCechFlat
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {ι : Type} (U : ι → Opens M)

open FirstQuadrant ResolutionSign

abbrev Terms (p q : ℕ) := Cochain A U q p

def entry (i n : ℕ) (v : Bicomplex c hc A U i n) : Ambient (Terms c hc A U) :=
  single (Terms c hc A U) n i (view c hc A U i n v)

theorem entry_mem (i n j : ℕ) (h : i+n=j) (v : Bicomplex c hc A U i n) :
    entry c hc A U i n v ∈ diagonal (Terms c hc A U) j := by
  have he : (j : ℤ) = (n : ℤ)+i := by omega
  rw [he]
  exact single_diagonal _ _ _ _

theorem entry_d (i n : ℕ) (b : Bicomplex c hc A U i n) :
    (signedDiagram c hc A U).d (entry c hc A U i n b) =
      entry c hc A U i (n+1) (d (CechSign.ab ((forms c hc A).K.X i)) U n b) +
      (-1 : ℤ)^n • entry c hc A U (i+1) n
        (CechSign.push U ((forms c hc A).K.d i (i+1)) n b) := by
  unfold entry
  rw [(signedDiagram c hc A U).d_single, view_d,view_push]
  congr 1
  let x := differential A (c.nativePrimalConnection hc A) U i n (view c hc A U i n b)
  change singleLM (Terms c hc A U) n (i+1) (((-1 : ℂ) ^ n) • x) =
    (-1 : ℤ) ^ n • singleLM (Terms c hc A U) n (i+1) x
  rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
  simp

theorem cancel_middle {V : Type*} [AddCommGroup V] (n : ℕ) (x y z : V) :
    (x + (-1 : ℤ)^(n+1) • y) - (-1 : ℤ)^(n+1) • (y - sign (n+1) • z) =
      x - sign (n+1+1) • z := by
  rw [smul_sub,smul_smul,sign_succ (n+1),pow_succ (-1 : ℤ) (n+1),mul_neg_one,neg_mul,neg_smul]
  abel

def endEntry (j : ℕ) (s : (Γ M).obj ((forms c hc A).K.cycles (j+1))) :=
  entry c hc A U (j+1) 0 (CechSign.aug ((forms c hc A).K.X (j+1)) U
    ((Γ M).map ((forms c hc A).K.iCycles (j+1)) s))

theorem telescope {i n j : ℕ} {v : Bicomplex c hc A U i (n+1)}
    {s : (Γ M).obj ((forms c hc A).K.cycles (j+1))}
    (st : CechSign.Steps (forms c hc A).K U i n v j s) (e : i+n=j) :
    ∃ b ∈ diagonal (Terms c hc A U) j, (signedDiagram c hc A U).d b =
      entry c hc A U i (n+1) v - sign (n+1) • endEntry c hc A U j s := by
  induction st with
  | @last i v b s hb hs =>
    refine ⟨entry c hc A U i 0 b, entry_mem c hc A U i 0 i rfl b, ?_⟩
    rw [entry_d,hb,hs,pow_zero,one_smul,show sign (0+1) = -1 by rfl,
      neg_one_smul, sub_neg_eq_add]
    rfl
  | @more i n j v b s hb _ ih =>
    obtain ⟨y,hy,hdy⟩ := ih (by omega)
    refine ⟨entry c hc A U i (n+1) b - (-1 : ℤ) ^ (n+1) • y,
      Submodule.sub_mem _ (entry_mem c hc A U i _ j e b) ((diagonal (Terms c hc A U) j).toAddSubgroup.zsmul_mem hy _), ?_⟩
    rw [map_sub,map_zsmul,entry_d,hb,hdy,cancel_middle]

end ANNS.ChapterII.LocalDeRham.Descent
