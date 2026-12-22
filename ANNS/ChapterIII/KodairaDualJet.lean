module

public import ANNS.ChapterIII.KodairaProjectiveMap
public import ANNS.ChapterIII.GermProbe
public import ANNS.ChapterIII.DualTaylor

/-! # ANNS III.2.136. Detecting the first jet by the dual-number specialization of every test curve -/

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

open AnalyticGeometry.Modification
open QuotientCoherence (germAt)
open Atlas.DoublePoint
open scoped DualNumber

variable {L} (c : TestMap A x ℂ)

def tangentJet : LocalRing A.object x →+* DualNumber ℂ :=
  DoublePoint.jet.comp c.probe

theorem tangent_germ (hx : x ∈ T) (s : A.Ring T) :
    tangentJet c (germAt A.object hx s) =
      ⟨s.val ⟨x,hx⟩,deriv (Atlas.extend s ∘ c.fn) 0⟩ := by
  change jetFun (c.probe _) = _
  rw [c.probe_germ hx s,jetFun_ofFun,Function.comp_apply,c.zero]
  exact TrivSqZeroExt.ext (Atlas.extend_eq s ⟨x,hx⟩) rfl

theorem tangent_first (z : LocalRing A.object x) :
    (tangentJet c z).fst = A.object.germValue x z := by
  obtain ⟨D,hz,f,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  let s : A.Ring D := f
  exact (congrArg TrivSqZeroExt.fst (tangent_germ c hz s)).trans
    (Atlas.value s ⟨x,hz⟩).symm

theorem first_square : maximal A x ^ 2 ≤ RingHom.ker (tangentJet c) := by
  rw [sq]
  apply Ideal.mul_le.mpr
  intro z hz w hw
  have a := (tangent_first c z).trans ((A.object.germValue_eq_zero _ _).mpr hz)
  have b := (tangent_first c w).trans ((A.object.germValue_eq_zero _ _).mpr hw)
  rw [RingHom.mem_ker,map_mul]
  apply TrivSqZeroExt.ext
  · change (tangentJet c z).fst * (tangentJet c w).fst = 0
    rw [a,zero_mul]
  · simp [TrivSqZeroExt.snd_mul,a,b]

theorem tangent_section (e : L.data.Frame T) (hx : x ∈ T) (t : sec L.sheaf ⊤) :
    tangentJet c (coefficient L e hx t 0) = ⟨inFrame L e t x,deriv (inFrame L e t ∘ c.fn) 0⟩ := by
  let s := readSection L e le_rfl (resM le_top t) 0
  refine (tangent_germ c hx s).trans ?_
  have h : Atlas.extend s ∘ c.fn =ᶠ[𝓝 (0:ℂ)] inFrame L e t ∘ c.fn := by
    filter_upwards [c.near hx] with z hz
    exact Atlas.extend_eq s ⟨_,hz⟩
  exact TrivSqZeroExt.ext rfl h.deriv_eq

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
