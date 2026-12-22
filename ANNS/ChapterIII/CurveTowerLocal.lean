module

public import ANNS.ChapterIII.CurveTowerChain

/-! # ANNS III.2.71–72. The stabilization criterion yields local finiteness of both the edges and the tails -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

open FiniteChange
open Filter
variable {D : CompactExhaustion R.space}

variable {P : Lifted f (singular R)}

/-- Every nontrivial edge is the universal blow-up of a single point still
singular at that stage. -/
def PointCenters (t : Tower f (singular R)) : Prop :=
  ∀ n, Over (t.edge n) ∅ ∨ ∃ y ∈ singular (t.level n),
    Over (t.edge n) {y} ∧ BlowsUp (vanishing (t.level n) {y}) (t.edge n)

variable (a : Over f (singular R)) (hf : FiniteMap f)
    (hd : ∀ p, localDim R p ≤ 1) (s : ∀ P : Lifted f (singular R), Move D P)

include hf hd in
theorem remaining (hk : IsCompact K) : ∀ᶠ n in atTop,
    singular (chain a s n).object ⊆
      (chain a s n).projection.val.base ⁻¹' (singular R \ K) := by
  obtain ⟨j,hj⟩ := D.exists_superset_of_isCompact hk
  filter_upwards [cleared a s hf hd j] with n hn y hy
  exact ⟨singular_above a _ y hy,fun h => hn y hy (hj h)⟩

def build : Tower f (singular R) where
  level n := (chain a s n).object
  initial n := (chain a s n).projection
  edge n := (s (chain a s n)).edge
  tail n := (chain a s n).lift
  start := identity_over a.target a.targetReduced
  next n := (s (chain a s n)).comp
  stage n := (s (chain a s n)).stage a
  compatible n := (s (chain a s n)).compatibility
  factor n := (chain a s n).eq.symm
  finite K hk := by
    filter_upwards [remaining a hf hd s hk] with n hn
    exact ⟨_,hn,FiniteChange.tail a hf (chain a s n),(s (chain a s n)).over⟩

theorem centers : PointCenters (build a hf hd s) :=
  fun n => (s (chain a s n)).center

include a hf hd in
theorem exists_tower (h : IsComplexManifold N) :
    ∃ t : Tower f (singular R), PointCenters t := by
  let _ := a.target.hausdorff
  let _ := a.target.countable
  let _ := remark_2_30 a.target
  let E := CompactExhaustion.choice R.space
  have he : ∀ p, localDim N p ≤ 1 := fun p =>
    (FiniteDimension.pointwise f a.source a.target hf p).trans (hd _)
  let m := fun P => Classical.choice (available a hf h he E P)
  exact ⟨build a hf hd m,centers a hf hd m⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion
