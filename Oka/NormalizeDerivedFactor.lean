module

public import Oka.NormalizeImageFactor
public import Oka.SteinFactorStalkLinear

/-! Derived direct image in a factorization with finite second map, for an independently specified composite. -/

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
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {T : Type} [TopologicalSpace T] {C : Functions T}
variable {l : TopCat.of Y ⟶ TopCat.of T} {k : TopCat.of T ⟶ TopCat.of X}

def derivedFactor [T2Space T] (u : Grauert.Map B A j)
    (v : Grauert.Map B C l) (w : Grauert.Map C A k)
    (e : l ≫ k = j) (d : FiniteOver k) (M : SheafOfModules.{0} B.R) (m : ℕ) :
    push w.ringMap (Grauert.imageModule v m M) ≅ Grauert.imageModule u m M :=
  finite_composition v w d M m ≪≫
    eqToIso (by subst j; rw [SteinFactor.map_unique u (v.comp w)])
end Oka.Grauert.Normalize
