module

public import ANNSUeda.Holonomy

/-! # ANNS IV.8.13. Power map on the discrete circle covering and the monodromy of tensor powers. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Ueda.Flat
namespace Monodromy

variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)
  (hV : ∀ j, IsOpen (V j)) (hc : ∀ x, ∃ j, x ∈ V j) (t : Flat.Cocycle V)

theorem power_coord (n : ℕ) (i j : J) (z : Z) (u : DiscreteCircle) :
    (t ^ n).discreteCoord V i j z (u ^ n) = (t.discreteCoord V i j z u) ^ n := by
  unfold Flat.Cocycle.discreteCoord
  split
  · rw [mul_pow]
    rfl
  · rfl

def power_map (n : ℕ) :
    (t.coveringCore V hV hc).TotalSpace → ((t ^ n).coveringCore V hV hc).TotalSpace :=
  fun e => ⟨e.proj, (show DiscreteCircle from e.snd) ^ n⟩

theorem continuous_power_map (n : ℕ) : Continuous (power_map V hV hc t n) := by
  let K := t.coveringCore V hV hc
  let L := (t ^ n).coveringCore V hV hc
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := K.localTrivAt p.proj
  let S := L.localTrivAt p.proj
  have hp : p ∈ T.source := K.mk_mem_localTrivAt_source p.proj p.snd
  have hn : power_map V hV hc t n ⁻¹' S.source ∈ 𝓝 p := by
    change K.proj ⁻¹' V (K.indexAt p.proj) ∈ 𝓝 p
    exact ((hV _).preimage K.continuous_proj).mem_nhds (K.mem_baseSet_at _)
  apply (S.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
  have ht := T.continuousAt hp
  have he : S.toOpenPartialHomeomorph ∘ power_map V hV hc t n =
      fun e => ((T e).1,(T e).2 ^ n) := by
    funext e
    exact Prod.ext rfl (power_coord V t n _ _ _ e.snd)
  rw [he]
  exact ht.fst.prodMk (ht.snd.pow _)

theorem power (n : ℕ) (x : Z) (γ : FundamentalGroup Z x) :
    (t ^ n).holonomy V hV hc x γ = t.holonomy V hV hc x γ ^ n := by
  have h := Ueda.Coverings.monodromy_natural (t.coveringCore_isCoveringMap V hV hc)
    ((t ^ n).coveringCore_isCoveringMap V hV hc) (power_map V hV hc t n)
    (continuous_power_map V hV hc t n) rfl γ.asHom ⟨⟨x,(1 : DiscreteCircle)⟩,rfl⟩
  have h' := congrArg (fun e => (show DiscreteCircle from e.snd)) h
  change (t ^ n).transport V hV hc γ.asHom ((1 : DiscreteCircle) ^ n) =
    t.transport V hV hc γ.asHom 1 ^ n at h'
  rw [one_pow] at h'
  exact (congrArg discreteCircleEquiv h').trans (map_pow _ _ _)

end Monodromy

end
end ANNS.ChapterIV.SmoothCurve
