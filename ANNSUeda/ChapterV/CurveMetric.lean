module

public import ANNSUeda.ChapterV.MetricGerm
public import ANNSUeda.ChapterV.SurfaceGrowth
public import ANNSUeda.UedaLine

/-! # ANNS V.4.4. The ordinary curve divisor and its holomorphic transition functions. -/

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

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

open DiscWeights
local notation "E" => ℂ × ℂ

/-- Use exactly the transition functions of the line bundle O(Z)
constructed for the Ueda comparison in IV.7.2. -/
def curveDivisor (A : System Z J Ω) (h : interior Z = ∅) : Divisor E Z J where
  patch := A.domain
  op := A.isOpen
  cover := A.covers
  thin := h
  eqn := A.coord
  hol := A.holomorphic
  vanishes := A.zero_iff
  unit := (A.divisorLine h).g
  hol_unit := (A.divisorLine h).hol
  nonzero := (A.divisorLine h).ne
  law := (A.divisorLine h).law
  relation := A.divisorLine_eq h

theorem radius_adapted (A : System Z J Ω) (h : interior Z = ∅) (hr : Radius Z r) :
    Adapted (curveDivisor A h) r := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers hx)
  let e := equation A.toCover i (⟨x,hx⟩ : Z) hi
  obtain ⟨K,hK,he⟩ := hr.compare e
  refine ⟨i,K,hi,hK,?_⟩
  filter_upwards [he,eventually_punctured_iff.mp hr.scale.pos x hx] with y hy hp
  exact ⟨hp,hy.2.2.1⟩

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem disc_weights_iff {U : Set X} {f : X → WithBot ℝ} :
    On E U f ↔ PshOn U f :=
  ⟨fun h => ⟨h.upper,h.disc⟩,fun h => ⟨h.upper,h.disc⟩⟩

end
end ANNS.ChapterV
