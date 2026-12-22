module

public import ANNSUedaBridge.FormalModulePowers

/-! # ANNS IV.2.16. A fixed frame for products on a common open set -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Constraint

/-- On a common open, the products give generators without any
analytic-space assumption on the ringed space. -/
theorem product_frame {D : DefiningIdeal R} {r : ℕ}
    (a : Fin r → Ringed.Sections R.space U)
    (e : ∀ y (u : y ∈ U), D.atPoint y ^ (n+1) = generatedAt (R := R) a u)
    (s : I → Coherence.Sec M U) (g : Spans M s) :
    Generates (Powers.condition D M n) (fun j : Fin r × I => a j.1 • s j.2) := by
  intro y u
  have v : Submodule.span (LocalRing R y) (Set.range fun i => atGerm M u (s i)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    exact (Submodule.mem_span_range_iff_exists_fun _).mpr ((spans s).mp g y u z)
  rw [Powers.condition,part,e y u,← v,generatedAt,Powers.products]
  apply congrArg (Submodule.span _)
  apply congrArg Set.range
  funext j
  exact (atGerm_smul u (a j.1) (s j.2)).symm

end FormalModules

end ANNS.ChapterIV.SteinLimit
