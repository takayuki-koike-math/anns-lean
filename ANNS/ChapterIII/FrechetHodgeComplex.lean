module

public import ANNS.ChapterIII.DolbeaultQuotient
public import ANNS.ChapterIII.DolbeaultChangeCover
public import ANNS.ChapterIII.CompactDolbeaultEstimate

/-! # ANNS III.2.120. Smooth complexes densely included in Hilbert spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.FrechetHodge
open Topology Filter Set Function NonnegativeCohomology DolbeaultQuotient
open scoped InnerProductSpace Classical
set_option maxRecDepth 4096


structure Stage where
  E : Type
  [add : AddCommGroup E]
  [complex : Module ℂ E]
  [real : Module ℝ E]
  [tower : IsScalarTower ℝ ℂ E]
  [uniform : UniformSpace E]
  [top : IsUniformAddGroup E]
  [cont : ContinuousSMul ℂ E]
  [contR : ContinuousSMul ℝ E]
  [linear : LocallyConvexSpace ℝ E]
  [poly : PolynormableSpace ℂ E]
  [complete : CompleteSpace E]
  [count : FirstCountableTopology E]
  [t2 : T2Space E]
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [hilbert : CompleteSpace H]
  j : E →L[ℂ] H
  injective : Injective j
  dense : DenseRange j

attribute [instance] Stage.add Stage.complex Stage.real Stage.tower Stage.uniform Stage.top
  Stage.cont Stage.contR Stage.linear Stage.poly Stage.complete Stage.count Stage.t2
  Stage.norm Stage.inner Stage.hilbert

structure ComplexData where
  stage : ℕ → Stage
  d : ∀ q, (stage q).E →L[ℂ] (stage (q+1)).E
  dSq : ∀ q, (d (q+1)).comp (d q) = 0
  b : ∀ q, (stage (q+1)).E →ₗ[ℂ] (stage q).E
  adjoint : ∀ q u v,
    ⟪(stage (q+1)).j (d q u),(stage (q+1)).j v⟫_ℂ = ⟪(stage q).j u,(stage q).j (b q v)⟫_ℂ

variable (C : ComplexData) (q : ℕ)

abbrev F := (C.stage q).E
abbrev Hilb := (C.stage q).H
abbrev j := (C.stage q).j
abbrev Coho := Group C.d C.dSq q

def prev (C : ComplexData) : ∀ q, F C (q-1) →ₗ[ℂ] F C q
  | 0 => 0
  | q+1 => (C.d q).toLinearMap

def down (C : ComplexData) : ∀ q, F C q →ₗ[ℂ] F C (q-1)
  | 0 => 0
  | q+1 => C.b q

def box : Module.End ℂ (F C q) :=
  (prev C q).comp (down C q) + (C.b q).comp (C.d q).toLinearMap

abbrev Harmonic := (box C q).ker

/-- Distributional regularity is tested against every smooth form. -/
def Regular (C : ComplexData) : Prop :=
  ∀ q, ∀ L : F C q →L[ℂ] ℂ, ∀ f : F C q,
    (∀ t, L (box C q t) = ⟪j C q f,j C q t⟫_ℂ) →
    ∃ u, ∀ t, L t = ⟪j C q u,j C q t⟫_ℂ

def FiniteCohomology (C : ComplexData) : Prop :=
  ∀ q, FiniteDimensional ℂ (Coho C q)

end ANNS.ChapterIII.FrechetHodge
