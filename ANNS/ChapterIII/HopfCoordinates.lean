module

public import ANNS.ChapterIII.HopfStrips
public import ANNS.ChapterIII.ProjectiveManifold

/-! # ANNS III.2.129. Changes of local lifts are given by a single dilation near each point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open ComplexGeometry Filter

def ambient : E ≃L[ℂ] H 2 := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)

def into (_p : P) : OpenPartialHomeomorph P (H 2) := by
  let : Nonempty P := ⟨_p⟩
  exact IsOpenEmbedding.toOpenPartialHomeomorph _
    (ambient.toHomeomorph.isOpenEmbedding.comp
      (show IsOpen ({0}ᶜ : Set E) from isClosed_singleton.isOpen_compl).isOpenEmbedding_subtypeVal)

def localChart (p : P) : Chart (Space ha hb) :=
  ⟨2,(slice ha hb p).symm.trans (into p)⟩

theorem chart_mem (p : P) : projection ha hb p ∈ (localChart ha hb p).e.source :=
  ⟨(slice ha hb p).map_source (strip_mem ha hb p),trivial⟩

theorem change_lift (p q : P) (z : Space ha hb) (hp : z ∈ (slice ha hb p).target)
    (hq : z ∈ (slice ha hb q).target) :
    ∃ k : ℤ, ∀ᶠ w in 𝓝 z, shift ha k ((slice ha hb p).symm w) = (slice ha hb q).symm w := by
  let f := slice ha hb p
  let g := slice ha hb q
  have he : projection ha hb (f.symm z) = projection ha hb (g.symm z) :=
    (f.right_inv hp).trans (g.right_inv hq).symm
  obtain ⟨k,hk⟩ := (orbit_iff ha hb _ _).mp he
  have hk' : shift ha k (f.symm z) = g.symm z := Subtype.ext hk.symm
  have h := (shift ha k).continuous.continuousAt.comp (f.symm.continuousAt hp)
  refine ⟨k,?_⟩
  filter_upwards [f.open_target.mem_nhds hp,h.eventually
    (g.open_source.mem_nhds (show (shift ha k ∘ f.symm) z ∈ g.source by
      rw [comp_apply,hk'];exact g.map_target hq))] with w hw hw'
  have a := g.left_inv hw'
  change g.symm (projection ha hb (shift ha k (f.symm w))) = _ at a
  rw [projection_shift,show projection ha hb (f.symm w) = w from f.right_inv hw] at a
  exact a.symm

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
