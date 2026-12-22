module

public import ANNSUedaBridge.TaylorJet
public import ANNSUedaBridge.LogarithmicLifts

/-! # ANNS IV.3.4. Locality on the analytic sheaf along the centre -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}


open Homogeneous
namespace Dilation
variable (d : Dilation C)
variable {p : C} {W : Set X} {f g : X → ℂ}

variable {A B : Opens C}

theorem coefficient_regular (n : ℕ) {a : ∀ p : A,Stalk p.val.val}
    (h : (convergent C).pred a) :
    (convergent C).pred (U := A) (fun p => d.coefficient p.val n (a p)) := by
  intro p
  obtain ⟨W,ho,hp,f,hf,he⟩ := h p
  let D := W ∩ d.act 0 ⁻¹' W
  have hd : IsOpen D := ho.inter (ho.preimage (d.parameter 0))
  have hk : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (d.weight n f) D :=
    fun y hy => (d.hol_weight n (x := y)
      (hf.contMDiffAt (ho.mem_nhds hy.2))).contMDiffWithinAt
  refine ⟨D,hd,⟨hp,?_⟩,d.weight n f,hk,?_⟩
  · simpa only [mem_preimage,d.fixed 0 _ p.val.property] using hp
  · intro q hq
    change d.coefficient q.val n (a q) = _
    rw [he q hq.1]
    exact Subtype.ext (d.coefficient_apply (p:=q.val) (f:=f) n rfl)

namespace Split
variable {d} (s : d.Split)

theorem regular (n : ℕ) {a : ∀ p : A,R p.val n} (ha : (jets C n).pred a) :
    (convergent C).pred (U := A) (fun p => s.taylor p.val n (a p)) := by
  apply Regular.locality IsInducing.subtypeVal
  intro p
  obtain ⟨W,hp,j,b,hb⟩ := lift_jets C n ⟨a,ha⟩ p
  refine ⟨W,hp,j,?_⟩
  have he : (fun q : W => s.taylor q.val n (a ⟨q.val,j q.property⟩)) =
      ∑ k ∈ Finset.range (n+1),fun q : W => d.coefficient q.val k (b.val q) := by
    funext q
    rw [Finset.sum_apply]
    exact (congrArg (s.taylor q.val n) (hb q).symm).trans (s.taylor_mk q.val n (b.val q))
  rw [he]
  exact ((convergent C).group W).sum_mem (fun k _ => d.coefficient_regular k b.property)

end Split
end Dilation
end
end ANNS.ChapterIV.JetTopology
