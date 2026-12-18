module

public import Oka.ClosedQuotientNil
public import Oka.ClosedQuotientCompact

/-! The ambient exponent is a local nilpotence bound for the reduction kernel, uniformly near compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (b : Atlas B) (h : IdealFamily.Local F)

theorem lower (b : Atlas B) (p : zeros F) : F p.val ≤ maximal D p.val :=
  (IdealFamily.zeros_iff D b F p.val).mp p.property

include h
theorem local_nil (p : zeros F) :
    ∃ (P : Opens (zeros F)), p ∈ P ∧
      Kills (reduction D F (lower D F b)) (exponent D F b p.val)
        (1 : Coeff (sheaf D F (zeros F)) P) := by
  obtain ⟨V,k,o,hv⟩ := mem_nhds_iff.mp (vanishing_power D F b h p.val)
  let U : Opens Y := ⟨V,o⟩
  exact ⟨Restriction.cut (zeros F) U,hv,nil_on D F (lower D F b) _ (fun x => k x.property)⟩

theorem compact_nil (k : IsCompact (zeros F)) :
    ∃ n, Kills (reduction D F (lower D F b)) n
      (1 : Coeff (sheaf D F (zeros F)) ⊤) := by
  obtain ⟨n,e⟩ := compact_support D F b h k
  exact ⟨n,nil_on D F (lower D F b) n (fun x => e x.val.val)⟩
end Oka.Grauert.ClosedQuotient
