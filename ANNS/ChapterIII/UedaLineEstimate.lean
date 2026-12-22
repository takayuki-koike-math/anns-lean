module

public import ANNS.ChapterIII.UedaSectionNorms
public import ANNS.ChapterIII.UedaComponents

/-! # ANNS III.2.204. The uniform Ueda estimate for genuine Čech cochains of invertible sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Bundle

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
variable {X : TopCat.{0}} {J : Type} {U : J → Opens X}
variable (B : ComplexGeometry.Atlas X)
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i)) {a : Edges U Torus}
attribute [local instance] Cech.realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {D : ℝ}

abbrev boundedZero (s : Cochains M U 0) :=
  BddAbove (sizes U (zeroValues B b s))

abbrev boundedOne (g : Cochains M U 1) :=
  BddAbove (sizes (doubles U) (oneValues B b g))

abbrev normZero (s : Cochains M U 0) :=
  supNorm U (zeroValues B b s)

abbrev normOne (g : Cochains M U 1) :=
  supNorm (doubles U) (oneValues B b g)

/-- The bound is a property of one fixed cover. In particular the module sheaf,
its unitary frames, the right hand side and its primitive are all quantified
after K is chosen. -/
def Estimate (hu : iSup U = ⊤) (φ : Class X ℝ →ₗ[ℝ] E) (D K : ℝ) : Prop :=
  ∀ (M : Modules.Mod B.object.space.toRingedSpace) (b : ∀ i, Frame M (U i))
    (a : Edges U Torus) (p : Presents (R := B.object) b hu a)
    (g : Cochains M U 1) (s : Cochains M U 0),
    boundedOne B b g → differential M U s = g →
    boundedZero B b s ∧
      quotientDistance φ D 0 (classOf hu a p.closed) * normZero B b s ≤ K * normOne B b g

theorem estimate [CompactSpace X] [T2Space X] [ConnectedSpace X] (hu : iSup U = ⊤)
    (hD : Larger φ D) :
    ∃ K : ℝ, 0 < K ∧ Estimate B hu φ D K := by
  obtain ⟨K,hK,k⟩ := euclidean B hu hD
  refine ⟨K,hK,?_⟩
  rintro M b a p g s h rfl
  have eq := delta_sizes B b hu p s
  unfold boundedOne at h
  rw [eq] at h
  have h' := k a p.closed _ (zero_hol B b s) h
  refine ⟨h'.1,?_⟩
  rw [quotientDistance,sub_zero]
  unfold normOne supNorm
  rw [eq]
  exact h'.2

theorem estimate_exists [CompactSpace X] [T2Space X] [ConnectedSpace X] (hu : iSup U = ⊤) :
    ∃ (n : ℕ) (e : Class X ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (D K : ℝ),
      Larger e.toLinearMap D ∧ 0 < K ∧ Estimate B hu e.toLinearMap D K := by
  obtain ⟨n,e,D,hD⟩ := distance_data B
  obtain ⟨K,hK,h⟩ := estimate B hu hD
  exact ⟨n,e,D,K,hD,hK,h⟩

end ANNS.ChapterIII.UedaEstimate.Bundle
