module

public import Oka.NormalizeExistence
public import Oka.SteinFinite
public import Oka.DerivedPush

/-! Exactness, coherence and the Stein property for normalizations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

variable [T2Space Y]
variable {j : TopCat.of Y ⟶ TopCat.of X} {g : Grauert.Map B A j}

theorem IsNormalization.exact (n : IsNormalization g)
    (S : ShortComplex (SheafOfModules.{0} B.R)) (e : S.ShortExact) :
    (S.map (direct g.ringMap)).ShortExact :=
  push_shortExact g.ringMap n.finite S e

theorem IsNormalization.acyclic (n : IsNormalization g) (q : ℕ)
    (M : SheafOfModules.{0} B.R) :
    IsZero (((direct g.ringMap).rightDerived (q+1)).obj M) :=
  higher_zero g.ringMap n.finite q M

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem IsNormalization.coherent (n : IsNormalization g)
    {M : SheafOfModules.{0} B.R} (hM : Coherent B.R M) :
    Coherent A.R (push g.ringMap M) :=
  coherent_via_iso (zeroth g.ringMap _).symm
    (proper_coherent g n.source n.target n.proper hM 0)

theorem IsNormalization.stein (n : IsNormalization g) (h : IsStein A) : IsStein B :=
  SteinFactor.finite_stein n.source n.target g n.proper n.finite h
end Oka.Grauert.Normalize
