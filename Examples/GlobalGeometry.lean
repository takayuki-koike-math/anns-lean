import ANNS.ChapterIII.GlobalGeometry

noncomputable section

open ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open TopologicalSpace Filter Set
open scoped Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : LocRingSpC} {p : R.space} {A N : Set R.space} {n : ℕ}

example (h : IsComplexManifold R) (ha : AnalyticSubset R A)
    (hi : Branches.Irreducible R p (setGerm R p A)) (hn : N ∈ 𝓝 p) :
    ∃ U : Opens R.space, p ∈ U ∧ (U : Set R.space) ⊆ N ∧
      IsConnected (Reduction.regularPart R A ∩ (U : Set R.space)) ∧
      A ∩ (U : Set R.space) ⊆ closure (Reduction.regularPart R A ∩ (U : Set R.space)) :=
  corollary_2_44 h ha hi hn

example (h : IsComplexManifold R) [ConnectedSpace R.space]
    (ha : AnalyticSubset R A) (hn : A ≠ univ) : IsConnected Aᶜ :=
  (Components.manifold_complement h ha hn).2.2

-- Oka can use the actual sheaf of a reduced space.
example (h : IsComplexSpace R) (hr : Reduced R) :
    Oka.Grauert.Atlas (ReducedFunctions.functions h hr) :=
  ReducedFunctions.atlas h hr

variable (h : IsComplexSpace R)
include h

example : LocallyFinite (Components.family R) := Components.family_finite h

example (hm : Maximal (fun Z ↦ AnalyticSubset R Z ∧ Components.Irreducible R Z) A) :
    ∃! i : Components.pieces R, closure i.val = A :=
  (Components.maximal_iff h).mp hm

example (hi : Branches.GloballyIrreducible R) : ∃ d : ℕ, Dimension.Pure R d :=
  Dimension.corollary_2_46 h hi

example (hn : Dimension.Pure R n) {P : SetGerm R p} (hp : Branches.Component R p ⊤ P) :
    Dimension.ofGerm R p P = n :=
  (Dimension.pure_iff_components h hn.1).mp hn p P hp

example : ∀ᶠ x in 𝓝 p, Dimension.localDim R x ≤ Dimension.localDim R p :=
  Dimension.dimension_near h p

example : UpperSemicontinuous (Dimension.localDim R) :=
  (Dimension.corollary_2_48 h).2.1
