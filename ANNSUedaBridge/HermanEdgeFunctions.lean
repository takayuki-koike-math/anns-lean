module

public import ANNSUedaBridge.HermanEdgePatch

/-! # ANNS III.3.11. Periodizing the weighted pieces and returning them to their original heights. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
def upperPiece (A d : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) :=
  periodize A (edgeRow d (topWeight d) f F)

def lowerPiece (A d : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) :=
  periodize A (edgeRow (-d) (botWeight d) f F)

def wallPiece (A d : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ) :=
  vertical (-d) (upperPiece A d f F) + vertical d (lowerPiece A d f F)

def edgeMass (N M : ℝ) := 64*(4*N*(M*Real.exp 2))

theorem edge_source (l : 1 ≤ A) (p : 0 ≤ d) (a : Profile N f) (j : EdgeJet d 3 M F) :
    Source A (edgeMass N M/4) (upperPiece A d f F) ∧
    Source A (edgeMass N M/4) (lowerPiece A d f F) := by
  rw [edgeMass,show 64*(4*N*(M*Real.exp 2))/4 = 16*(4*N*(M*Real.exp 2)) by ring]
  exact ⟨((top_weight p).patch a j).source l,((bot_weight p).patch a j).source l⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
