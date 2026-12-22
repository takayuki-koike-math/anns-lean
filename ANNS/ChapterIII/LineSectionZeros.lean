module

public import ANNS.ChapterIII.LineSectionFamily
public import ANNS.ChapterIII.CartierProducts

/-! # ANNS III.2, (197). A nonzero section on a connected manifold defines an effective Cartier divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open QuotientCoherence (germAt germAt_res)
open Descent.Frame (sec resR resM)
open Along LocalEquation
namespace Section
variable {M : Mod R} (c : Framing M) (s : sec M ⊤)

theorem zero_of_germs (h : ∀ x,(equations c s).germ x = 0) : s = 0 := by
  have hl (i : c.I) : localValue c s i = 0 := by
    apply TopCat.Presheaf.section_ext R.space.sheaf (c.family i)
    intro p hp
    obtain ⟨u,hu⟩ := germ_assoc c s (i:=i) ⟨p,hp⟩
    rw [h,zero_mul] at hu
    rw [map_zero]
    exact hu.symm
  apply sec_ext c.total
  intro i
  let l : (⊤ : Opens R.space) ⊓ c.family i ≤ c.family i := inf_le_right
  apply (Framing.coord (c.frame i) l).injective
  change Frame.val (c.frame i) l (resM le_top s) = Frame.val (c.frame i) l (resM le_top 0)
  have h₀ : resM (M:=M) (T:=⊤) (D:=(⊤ : Opens R.space) ⊓ c.family i) le_top 0 = 0 :=
    map_zero _
  rw [← restrict,h₀,hl,map_zero,map_zero]

variable (h : IsComplexManifold R) [PreconnectedSpace R.space] (hs : s ≠ 0)

include h hs
theorem regular : Cartier.RegularFamily (equations c s) := by
  apply Cartier.regular_of_ne h
  intro p hz
  exact hs (zero_of_germs c s fun q => Along.zero_on h isPreconnected_univ
    (mem_univ _) hz q (mem_univ _))

def divisor := Cartier.ofFamily (regular c s h hs)

theorem effective : Cartier.Effective (divisor c s h hs) := Cartier.effective_family _

variable (i : c.I)

theorem regular_val : LocalEquation.Regular R (localValue c s i) :=
  Cartier.regular_rep (regular c s h hs) (germ_assoc c s)

open Fractions

theorem defines : Cartier.Defines (divisor c s h hs) (liftUnit (regular_val c s h hs i)) := by
  apply Cartier.defines_iff.mpr
  intro p
  change Cartier.cl _ (atUnit R p (liftUnit _)) = Cartier.positive (regular c s h hs p.val)
  rw [at_lift]
  exact (Cartier.same_positive _ _).mpr (germ_assoc c s p).symm

end Section

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex