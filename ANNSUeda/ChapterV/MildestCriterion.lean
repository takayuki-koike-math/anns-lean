module

public import ANNSUeda.ChapterV.OuterPeak

/-! # ANNS V.4.2. A topological form of the two-sign argument. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

variable {U K : Set X} {x : X}

def LocalPeaks (U : Set X) (v : X → ℝ) : Prop :=
  ∀ x ∈ U,IsLocalMax v x → ∀ᶠ y in 𝓝 x,v y = v x

theorem bounded_of_penalized [NeBot (punctured Z)] [T2Space X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X]
    (hc : IsCompact Z) (ho : IsOpen U) (hs : Z ⊆ U)
    (hu : UpperSemicontinuousOn u (U \ Z)) (hd : Diverges Z ψ) (hl : Slower Z u ψ)
    (hp : ∀ ε : ℝ,0 < ε → UpperSemicontinuousOn (penalized u ψ ε) (U \ Z) ∧
      LocalPeaks (U \ Z) (penalized u ψ ε)) : BoundedAbove Z u := by
  obtain ⟨D,hD,hz,hsub,hpos⟩ := shrink hd.positive (ho.mem_nhdsSet.mpr hs)
  obtain ⟨K,hk,hi,hkd,ht⟩ := compact_touching hc hD hz
  have hku : K \ Z ⊆ U \ Z := fun _ hx => ⟨hsub (hkd hx.1),hx.2⟩
  apply OuterControl.bounded hi
  apply attains_outer hk hi (hu.mono hku) (fun x hx => (hpos x ⟨hkd hx.1,hx.2⟩).le)
  intro ε he
  obtain ⟨hv,hp'⟩ := hp ε he
  exact outer_of_plateau hc.isClosed hk (nonempty_diff hi) ht (hv.mono hku)
    (hl.penalized_limit hd he) (fun x hx => hp' x (hku ⟨interior_subset hx.1,hx.2⟩))

end
end ANNS.ChapterV
