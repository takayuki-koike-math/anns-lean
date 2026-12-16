module

public import ANNS.ChapterII.CompactLeraySequence
public import ANNS.ChapterI.NonnegativeCohomologyTopology
public import ANNS.ChapterI.FrechetQuotient

/-! # II.3.118. The complex topological vector spaces of ordered Čech cochains

The additive maps are the same Čech differentials as in II.3.75–79.
A choice of complex vector space topologies on sections supplies the scalar
action and the continuity data. Completeness, separatedness and countable
seminorms will only be required on intersections of the chosen cover.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


variable (F : AbSheaf X) (U : ι → Opens X)

/-- Structures on sections, without any condition on the range of a differential. -/
class SectionSpaces where
  modC : ∀ D : Opens X, Module ℂ (S F.obj D)
  unif : ∀ D : Opens X, UniformSpace (S F.obj D)
  group : ∀ D : Opens X, IsUniformAddGroup (S F.obj D)
  smul : ∀ {D E : Opens X} (h : D ≤ E) (z : ℂ) (x : S F.obj E),
    res F.obj h (z • x) = z • res F.obj h x
  cont : ∀ {D E : Opens X} (h : D ≤ E), Continuous (res F.obj h)

attribute [instance_reducible] SectionSpaces.modC SectionSpaces.unif
attribute [instance] SectionSpaces.modC SectionSpaces.unif SectionSpaces.group
variable [SectionSpaces F]

def diff (n : ℕ) : A F U n →L[ℂ] A F U (n+1) where
  toFun := d F U n
  map_add' := map_add _
  map_smul' z x := by
    funext t
    change coboundary F.obj U n (z • x) t = z • coboundary F.obj U n x t
    rw [coboundary_apply,coboundary_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,SectionSpaces.smul,smul_comm]
  cont := by
    apply continuous_pi
    intro t
    change Continuous (fun x ↦ coboundary F.obj U n x t)
    simp_rw [coboundary_apply]
    apply continuous_finsetSum
    intro i _
    have h : Continuous (fun a : A F U n ↦ a (t ∘ i.succAbove)) :=
      continuous_apply (t ∘ i.succAbove)
    exact ((SectionSpaces.cont (F := F) (meet_le U i.succAbove t)).comp h).const_smul
      ((-1:ℤ)^i.val)

abbrev δ (n : ℕ) : A F U n →ₗ[ℂ] A F U (n+1) := (diff F U n).toLinearMap

theorem square (n : ℕ) (a : A F U n) : δ F U (n+1) (δ F U n a) = 0 :=
  coboundary_sq _ _ _ _

abbrev Zc (n : ℕ) := cycles (δ F U) n
abbrev Bc (n : ℕ) := boundaries (δ F U) (square F U) n
abbrev Q (n : ℕ) := Cohomology (δ F U) (square F U) n

variable {U : ι → Opens X} {V : κ → Opens X}

def pullL (r : Refinement U V) (n : ℕ) : A F U n →L[ℂ] A F V n where
  toFun := pull F.obj r n
  map_add' := map_add _
  map_smul' z a := by
    funext t
    exact SectionSpaces.smul (F := F) (refine_le r t) z (a (r.index ∘ t))
  cont := continuous_pi fun t ↦ (SectionSpaces.cont (F := F) (refine_le r t)).comp
    (continuous_apply (r.index ∘ t))

theorem pullL_diff (r : Refinement U V) (n : ℕ) (a : A F U n) :
    pullL F r (n+1) (δ F U n a) = δ F V n (pullL F r n a) :=
  (d_pull r a).symm

def pullQ (r : Refinement U V) (n : ℕ) : Q F U n →L[ℂ] Q F V n :=
  { cohomologyMap (δ F U) (square F U) (δ F V) (square F V)
      (fun i ↦ (pullL F r i).toLinearMap) (pullL_diff F r) n with
    cont := by
      apply isQuotientMap_quot_mk.continuous_iff.mpr
      have hc : Continuous (cyclesMap (δ F U) (δ F V)
          (fun i ↦ (pullL F r i).toLinearMap) (pullL_diff F r) n) :=
        ((pullL F r n).continuous.comp continuous_subtypeVal).subtype_mk _
      exact continuous_quot_mk.comp hc }

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
