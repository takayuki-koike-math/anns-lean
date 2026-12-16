module

public import ANNS.ChapterII.CechAmbientStep
public import ANNS.ChapterII.CompactOpenComparison
public import ANNS.ChapterII.CompactFrechetStages

/-! # ANNS II.3.118. Ambient Ext and the Leray isomorphisms on the unions. -/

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

namespace Along

variable {F : AbSheaf X} {Z : Set X}

open Trace FrechetCech
variable {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}
variable [T2Space (TopCat.of ((iSup U : Opens X) : Set X))]
    [ParacompactSpace (TopCat.of ((iSup U : Opens X) : Set X))]

/-- Comparison on the union with ambient Ext, without any choice of a smaller cover. -/
def ambientEquiv (hu : OnUnion F U) (n : ℕ) :
    Hc F U n ≃+ ambient F (iSup U) n :=
  ((AddEquiv.ofBijective
    (onCoh (iSup U : Opens X) F U n).hom.toAddMonoidHom
    (union_bijective F U n)).trans (AddEquiv.ofBijective _ (leray_bijective hu n))).trans
      (AddEquiv.ofBijective _ (theta_bijective (iSup U) F n)).symm

theorem ambientEquiv_theta (hu : OnUnion F U) (z : Hc F U n) :
    theta (V := iSup U) (Z := (iSup U : Opens X)) (Set.Subset.refl _) F n
      (ambientEquiv hu n z) = result U (Set.Subset.refl _) z := by
  unfold ambientEquiv
  rw [AddEquiv.trans_apply]
  exact (AddEquiv.ofBijective _ (theta_bijective (iSup U) F n)).apply_symm_apply _

theorem ambientEquiv_represents (hu : OnUnion F U) (z : Hc F U n) :
    Represents z (ambientEquiv hu n z) := by
  obtain ⟨x,hx⟩ := represents_exists z
  have e := (theta_bijective (iSup U) F n).1
    ((ambientEquiv_theta hu z).trans (hx _ (Set.Subset.refl _)).symm)
  rwa [e]

omit [T2Space (TopCat.of ((iSup U : Opens X) : Set X))]
    [ParacompactSpace (TopCat.of ((iSup U : Opens X) : Set X))] in
theorem union_le (r : Refinement U V) : iSup V ≤ iSup U :=
  iSup_le fun j ↦ (r.le j).trans (le_iSup U (r.index j))

variable [T2Space (TopCat.of ((iSup V : Opens X) : Set X))]
    [ParacompactSpace (TopCat.of ((iSup V : Opens X) : Set X))]

theorem ambientEquiv_refine (hu : OnUnion F U) (hv : OnUnion F V)
    (r : Refinement U V) (z : Hc F U n) :
    ambientEquiv hv n (onH F.obj r n z) =
      restriction (union_le r) (ambientEquiv hu n z) := by
  apply (theta_bijective (iSup V) F n).1
  exact (ambientEquiv_theta hv _).trans
    (represents_refine r z _ (ambientEquiv_represents hu z) _ (Set.Subset.refl _)).symm

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
