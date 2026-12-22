module

public import ANNSUedaBridge.UnionConvex
public import ANNSUedaBridge.FiniteLimit
public import ANNSUedaBridge.SteinStrictLF

/-! # ANNS IV.1.44. The two Fréchet sequences for a decreasing sequence of covers. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII.FiberExpansion
open UnionOne
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]
open Topology

namespace Nest
variable (U₀ : ℕ → I → Opens X) (hU : Antitone U₀) {i j k : ℕ}

def step (l : i ≤ j) : Cech.Refines (U₀ i) (U₀ j) :=
  ⟨id,fun t => hU l t⟩

theorem same (q : ℕ) (x : Cech.Cochains (X:=X) M (U₀ i) q) :
    Cech.restriction M (step U₀ hU (le_refl i)) q x = x := by
  funext t
  exact OrderedCech.res_id (Cech.ab M).obj (x t)

theorem chain (q : ℕ) (a : i ≤ j) (b : j ≤ k)
    (x : Cech.Cochains (X:=X) M (U₀ i) q) :
    Cech.restriction M (step U₀ hU b) q
      (Cech.restriction M (step U₀ hU a) q x) =
        Cech.restriction M (step U₀ hU (a.trans b)) q x := by
  funext t
  exact OrderedCech.res_res (Cech.ab M).obj (refine_le (step U₀ hU b) t)
    (refine_le (step U₀ hU a) t) (x t)

def vertices : Sequence where
  E i := Cech.Cochains (X:=X) M (U₀ i) 0
  move _ _ l := Cech.restriction M (step U₀ hU l) 0
  same _ x := same M U₀ hU 0 x
  chain _ _ _ a b x := chain M U₀ hU 0 a b x

def cocycles [Countable I] : Sequence where
  E i := cycles (X:=X) M (U₀ i)
  poly i := cycles_convex (X:=X) (U:=U₀ i) M
  move _ _ l := pullZ M (step U₀ hU l)
  same _ x := Subtype.ext (same M U₀ hU 1 x.val)
  chain _ _ _ a b x := Subtype.ext (chain M U₀ hU 1 a b x.val)

def differential [Countable I] :
    Differential (vertices M U₀ hU) (cocycles M U₀ hU) where
  d i := delta M (U₀ i)
  natural _ _ l x := Subtype.ext
    (DFunLike.congr_fun (Cech.lower_square (X:=X) M (step U₀ hU l) 1) x)

end Nest
end LinearTube
end
end ANNS.ChapterIV.JetTopology
