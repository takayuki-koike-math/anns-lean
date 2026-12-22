module

public import ANNSUedaBridge.PrimitiveAfterShrink

/-! # ANNS IV.1.41. Cochain restrictions in (276). -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions Panels
open scoped Panels Functions
namespace Shrinking.SteinSequence
variable (S : SteinSequence C)

theorem decreasing (h : n ≤ m) (i : Fin S.size) : S.patch m i ≤ S.patch n i := by
  have he : Antitone (fun k => S.patch k i) :=
    antitone_nat_of_succ_le fun k _ hx => S.shrink k i (subset_closure hx)
  exact he h

def refines (h : n ≤ m) : Refines (S.panels m) (S.panels n) :=
  ⟨id,S.decreasing h⟩

def res (h : n ≤ m) : (S.panels n).cycles →L[ℂ] (S.panels m).cycles :=
  (S.refines h).pull

def resZero (h : n ≤ m) : (S.panels n).Vertices →L[ℂ] (S.panels m).Vertices :=
  ContinuousLinearMap.pi (fun i =>
    (restrictMap (S.decreasing h i)).comp ((S.panels n).vertexAt i))

theorem res_self (v : (S.panels n).cycles) : S.res le_rfl v = v := by
  apply (S.panels n).ext_cycles
  intros
  rfl

theorem res_trans {k : ℕ} (h : n ≤ m) (l : m ≤ k) (v : (S.panels n).cycles) :
    S.res l (S.res h v) = S.res (h.trans l) v := rfl

theorem res_commutes (h : n ≤ m) (b : (S.panels n).Vertices) :
    S.res h ((S.panels n).boundary b) = (S.panels m).boundary (S.resZero h b) := rfl

theorem res_class (h : n ≤ m) (v : (S.panels n).cycles) :
    (S.panels m).toGerm (S.res h v) = (S.panels n).toGerm v :=
  (S.refines h).pull_class v

theorem cofinal_union {W : Opens X} (h : C ⊆ W) :
    ∀ᶠ m in atTop,(S.panels m).whole ≤ W :=
  (S.cofinal W h).mono fun _ hh => iSup_le hh

end Shrinking.SteinSequence

end
end ANNS.ChapterIV.JetTopology
