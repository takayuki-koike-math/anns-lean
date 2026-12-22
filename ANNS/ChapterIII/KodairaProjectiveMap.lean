module

public import ANNS.ChapterIII.KodairaHyperplanes

/-! # ANNS III.2.136. Independence of the frame, regularity and separation by global sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open ProjectiveAtlas
variable {L} (σ : H (n+1) →ₗ[ℂ] Global L) {F : X → Space n}

namespace Defines

variable {σ} (h : Defines σ F)

include h

theorem generates : Generates σ := by
  intro z
  have hq : Module.finrank ℂ (H (n+1) ⧸ LinearMap.ker (atFiber σ z)) = 1 := by
    rw [← h z]
    exact (hyperplanes n (F z)).codim
  let _ := Module.Finite.of_surjective
    (L.data.frameEquiv _ z (L.data.cover z).choose_spec).symm.toLinearMap
    (L.data.frameEquiv _ z (L.data.cover z).choose_spec).symm.surjective
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← (atFiber σ z).quotKerEquivRange.finrank_eq,hq,L.data.rank]

theorem formula (e : L.data.Frame T) (hx : x ∈ T) :
    F x = Projectivization.mk ℂ (vectorIn σ e x) (vector_ne_zero σ h.generates e hx) :=
  same_hyperplane ((h x).trans (coordinates_kernel σ e hx _).symm)

theorem unique {G : X → Space n} (k : Defines σ G) : F = G :=
  funext fun z => same_hyperplane ((h z).trans (k z).symm)

theorem regular : A.Regular (ProjectiveAtlas.standard n) F := by
  intro z
  obtain ⟨i,hi⟩ := L.data.cover z
  let e := L.data.localFrame i
  apply Tautological.mk_regular (basis n) (vector_good σ e hi) (vector_ne_zero σ h.generates e hi)
  filter_upwards [(L.data.U i).isOpen.eventually_mem hi] with w hw
  rw [h.formula e hw]
  exact Tautological.mem_line _ _

theorem injective (hint : Interpolates L) (hs : Surjective σ) : Injective F := by
  intro z w he
  by_contra hn
  obtain ⟨i,hi⟩ := L.data.cover z
  obtain ⟨j,hj⟩ := L.data.cover w
  let e := L.data.localFrame i
  let f := L.data.localFrame j
  obtain ⟨t,ht⟩ := hint.pair hn e f hi hj (0,1)
  obtain ⟨v,hv⟩ := hs (L.data.fromSheaf ⊤ t)
  have ha : evalFrame L e z (σ v) = 0 := by
    rw [hv,eval_section,← value_eq L e hi]
    exact congrArg Prod.fst ht
  have hb : evalFrame L f w (σ v) = 1 := by
    rw [hv,eval_section,← value_eq L f hj]
    exact congrArg Prod.snd ht
  have hc : v ∈ LinearMap.ker (atFiber σ w) := by
    rw [← h w,← he,h z]
    exact (eval_zero_iff L e hi (σ v)).mp ha
  exact one_ne_zero (hb.symm.trans ((eval_zero_iff L f hj (σ v)).mpr hc))

theorem embedding_top [CompactSpace X] (hint : Interpolates L) (hs : Surjective σ) :
    Topology.IsEmbedding F :=
  (h.regular.continuous.isClosedEmbedding (h.injective hint hs)).isEmbedding

end Defines

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
