module

public import Oka.RestrictionRightExact
public import Oka.FiniteComparisonLinear

/-! Closed induced inclusions are finite. Their higher direct images vanish and their direct image preserves cohomology linearly. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (h : IsClosed E)
include h

theorem finite : FiniteOver (inclusion E) where
  finite y := Set.Subsingleton.finite fun _ hx _ hz =>
    Subtype.ext ((show inclusion E _ = y from hx).trans (show inclusion E _ = y from hz).symm)
  closed p P t := by
    have hc := h.isClosedEmbedding_subtypeVal.isClosedMap _ P.isOpen.isClosed_compl
    refine ⟨⟨_,hc.isOpen_compl⟩,?_,?_⟩
    · rintro ⟨x,hx,ex⟩
      exact hx (t ⟨x,ex⟩)
    · intro x hx
      by_contra hn
      exact hx ⟨x,hn,rfl⟩

variable [T2Space Y] (K : SheafOfModules.{0} (B.induced E).R)

theorem higher (q : ℕ) : IsZero (((direct (map D E)).rightDerived (q + 1)).obj K) :=
  Transfer.higher_zero (map D E) (finite h) q K

def cohomology (q : ℕ) :
    let _ := Serre.complexModule (inducedScalars D c E) K q
    let _ := Serre.complexModule c (push (map D E) K) q
    (under K).H q ≃ₗ[ℂ] (under (push (map D E) K)).H q :=
  FiniteComparison.linear (map D E) K (finite h) c q
end Oka.Grauert.Restriction
