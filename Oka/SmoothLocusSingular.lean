module

public import Oka.SmoothLocusComponents
public import Oka.SmoothLocusEmbedding
public import Oka.ComponentsUnion

/-! Analyticity of the singular locus without any equidimensionality or reducedness hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {x : X} {y : Y} {m : ℕ}

def singular (X : AnalyticSpace) : Set X := {x | ¬IsRegularLocalRing (X.LocalRing x)}

theorem component_excess (p : E ∈ components X.A univ) :
    AnalyticSubset X.A {x ∈ E | localDim X.A E x < embeddingDimension x} := by
  obtain ⟨d,w⟩ := pure_dimension X.atlas p.1.1 p.1.2.1
  have e : {x ∈ E | localDim X.A E x < embeddingDimension x} =
      E ∩ {x | d+1 ≤ embeddingDimension x} := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff]
    exact and_congr_right fun u => by rw [w x u,Nat.cast_lt]; exact Iff.rfl
  rw [e]
  exact AnalyticSets.inter p.1.1 (embedding_analytic X _)

theorem analytic (X : AnalyticSpace) : AnalyticSubset X.A (singular X) := by
  let I := components X.A univ
  let D : I → Set X := fun i => {x ∈ i.val | localDim X.A i.val x < embeddingDimension x}
  have e : singular X = ⋃ i, D i := by
    ext x
    constructor
    · intro t
      obtain ⟨E,p,u,b⟩ := component_max X.atlas (analytic_univ _) (mem_univ x)
      exact mem_iUnion.mpr ⟨⟨E,p⟩,u,b.trans_lt ((strict_iff x).mpr t)⟩
    intro w h
    obtain ⟨i,u,k⟩ := mem_iUnion.mp w
    have l := component_dimension ((criterion x).mp h).2 i.property u
    exact k.ne (l.trans ((regular_iff x).mp h))
  have b : LocallyFinite D := Components.shrink _
    (locally_finite X.atlas (analytic_univ _)) D (fun _ _ w => w.1)
  rw [e]
  exact Components.analytic_union D b (fun i => component_excess i.property)

theorem reduced_reg (r : ∀ x : X, IsReduced (X.LocalRing x)) :
    (singular X)ᶜ = reg X.A := by
  ext x
  simp only [mem_compl_iff,singular,mem_ofPred_eq,not_not,criterion,and_iff_right (r x)]

theorem reg_compl (X : AnalyticSpace) : AnalyticSubset X.A (reg X.A)ᶜ := by
  have e := reduced_reg (X := X.reduction) (reduced_stalk X.A)
  have l : (reg X.A)ᶜ = singular X.reduction := (congrArg (fun S : Set X.reduction => Sᶜ) e.symm).trans
    (compl_compl _)
  rw [l]
  exact analytic X.reduction

theorem open_regular (X : AnalyticSpace) : IsOpen {x : X | IsRegularLocalRing (X.LocalRing x)} :=
by
    have e : (singular X)ᶜ = {x : X | IsRegularLocalRing (X.LocalRing x)} :=
      Set.ext fun _ => not_not
    exact e ▸ (analytic X).closed.isOpen_compl
end Oka.Grauert.AnalyticSpace.SmoothLocus
