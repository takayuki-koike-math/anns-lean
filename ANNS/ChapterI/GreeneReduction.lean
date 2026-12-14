module

public import ANNS.ChapterI.GreeneLayers
public import ANNS.ChapterI.GreeneLocalRunge

/-! # ANNS I.8.66 — three scalar and topological ingredients suffice on an open manifold
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

variable [ChartedSpace (Chart n) M]

namespace EllipticKernel
variable (P : EllipticKernel H n m)
variable {P} [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]

open Metric
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ,Chart n) ∞ M]

def Runge.blocks [NormalSpace M] [LocallyConnectedSpace M] (hr : P.Runge)
    (X : CompactExhaustion M) (C : Colour M) : Blocks H where
  old := C.old X
  block := C.fresh X
  finite := C.fresh_compact X
  mono := C.old_mono X
  cofinal _ := C.cofinal X
  retain := C.fresh_subset X
  approximate i := hr.two_constants (C.old_compact X i) (C.fresh_compact X i)
    (C.fresh_disjoint X i) (C.fresh_noHoles X i)

/-- The outstanding hypotheses correspond to local harmonic coordinates, scalar
Runge approximation, and the coloured cover of [GW, §1 and Lemmas 2,10].
In particular no proper map, point-separating family or immersion is assumed. -/
theorem proper_embedding (hn : 2 ≤ n) (hr : P.Runge) (hl : P.LocalDirections)
    (C : Fin (n+1) → Colour M) (hc : ∀ x,∃ j i,x ∈ (C j).part i) :
    ∃ f : M → Fin (2*n+1) → ℝ,(∀ i,∃ g : H,∀ x,f x i = g.val x) ∧
      IsProperMap f ∧ Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Chart n) M
  let X := CompactExhaustion.choice M
  have hs := P.separates (hr.point hn) (hr.local_approx hl hn)
  have hcov : Covers (fun j ↦ hr.blocks X (C j)) := by
    intro x
    obtain ⟨j,i,hx⟩ := hc x
    exact ⟨j,(C j).mem_fresh X hx⟩
  have hf : finrank ℝ (Chart n) = n := by simp [Chart]
  have he := embedding_of_fewer_blocks (Nat.succ_pos n) (by rw [hf]; omega)
    P.closed hs _ hcov
  rw [hf] at he
  obtain ⟨f,hp,hi⟩ := he
  exact ⟨realize f,fun i ↦ ⟨f i,fun _ ↦ rfl⟩,hp,hi⟩

end EllipticKernel

end ANNS.GreeneWu
