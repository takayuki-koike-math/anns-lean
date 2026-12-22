module

public import ANNSUedaBridge.FormalIVPrimeEquations
public import ANNSUedaBridge.FormalIVNearNoetherian
public import ANNS.ChapterIII.RepresentativesChart
public import ANNS.ChapterIII.ManifoldQuotients

/-! # ANNS IV.2.14. Noetherianity of sections over a semianalytic Stein compactum -/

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

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

/-- Local ambient presentations may be chosen independently point by point. -/
def Semianalytic (R : LocRingSpC) (K : Set R.space) : Prop :=
  ∀ x ∈ K, SemianalyticAt R K x

theorem Semianalytic.prime (h : IsComplexSpace R) (s : Semianalytic R K)
    (c : IsClosed K) : PrimeTest R K := by
  intro x hx D d q
  obtain ⟨U,u,m,t,e⟩ := d.equations
  obtain ⟨r,O,n,g,j,o,⟨z,rfl⟩,v,_⟩ := IteratedQuotient.presentation h t x u
  let P := DefiningIdeal.generated (R := model O) g
  have b : IsComplexSpace P.object :=
    P.isComplexSpace (example_2_3_domain O)
      (DefiningIdeal.generated_coherent (R := model O) g (Atlas.domain O).coherent).1
  exact on_presentation j b d q hx (s _ hx) c _ (pull_generated j v t e z)

/-- Frisch's theorem in the semianalytic case, including nonreduced
complex spaces and compacta with empty interior. -/
theorem frisch {h : IsComplexSpace R} (k : Near.SteinAround h K)
    (s : Semianalytic R K) : IsNoetherianRing (Near.Sec R K) := by
  let _ := h.hausdorff
  exact noetherian k (s.prime h k.compact.isClosed)

end Frisch

end ANNS.ChapterIV.SteinLimit
