module

public import Oka.UniformSumCoherent
public import Oka.ComponentsAlongIdeal
public import Oka.JetInterpolationCoherent
public import Oka.SubspaceVanishing

/-! Locally generated systems of ideals in analytic stalks, including the ideal of a closed analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}

abbrev Ideals (S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) := ∀ p : Y, Ideal (stalk S p)

def Defines (P : Ideals S) (v : I → Coeff S U) : Prop :=
  ∀ (y : Y) (hy : y ∈ U), P y = Nullstellensatz.generated v hy

def Local (P : Ideals S) : Prop :=
  ∀ p, ∃ U : Opens Y, p ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (v : I → Coeff S U), Defines P v

variable {P : Ideals S} {v : I → Coeff S U}

theorem Defines.restrict (h : Defines P v) (i : V ≤ U) :
    Defines P (fun j => ρ S i (v j)) :=
  fun y hy => (h y (i hy)).trans (Nullstellensatz.restricted v i hy).symm

theorem Defines.mem (h : Defines P v) (hy : y ∈ U) (j : I) :
    StalkRing.germ S hy (v j) ∈ P y := by
  rw [h y hy]
  exact Ideal.subset_span (mem_range_self _)

theorem analytic (b : Atlas B) (h : AnalyticSubset B E) :
    Local (Components.along D E) := by
  intro p
  obtain ⟨U,hp,I,fI,s,k⟩ := generating (Nullstellensatz.finite D b h) p
  exact ⟨U,hp,I,fI,fun j => (s j).val,fun _ hy => Components.along_eq D hy s k⟩
end Oka.Grauert.IdealFamily
