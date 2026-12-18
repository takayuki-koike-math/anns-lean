module

public import Oka.SubspaceMatrix
public import Oka.SubspaceWindow

/-! Finite local presentations restrict to arbitrary subsets. Coherence follows wherever the induced ring sheaf is coherent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (E)

theorem restrict_presentation (h : Presented M) : Presented (sheaf D c M E) := by
  intro p
  obtain ⟨U,V,i,hv,I,J,fI,fJ,s,t,hs,ht⟩ := h p.val
  exact ⟨cut E U,cut E V,cut_le E i,hv,I,J,fI,fJ,columnsOn D c E s,matrixOn D E t,
    generates D c s hs E,matrix_relators D c E hs ht⟩

theorem coherent_of_ring (h : Coherent S M)
    (k : Coherent (B.induced E).R (SheafOfModules.unit (B.induced E).R)) :
    Coherent (B.induced E).R (sheaf D c M E) :=
  (restrict_presentation D c E (presented h)).coherent k

theorem finite_type (h : M.IsFiniteType) : (sheaf D c M E).IsFiniteType := by
  apply finite_of
  intro x
  obtain ⟨U,hu,I,fI,s,k⟩ := generating h x.val
  exact ⟨cut E U,hu,I,fI,columnsOn D c E s,generates D c s k E⟩
end Oka.Grauert.Restriction
