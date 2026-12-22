module

public import ANNSUedaBridge.FormalEdges

/-! # ANNS IV.6.15, arbitrary dimension. From the pointwise transition equation to a cochain in the ideal power -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
variable {F : Completed P J} {S : Normalization (F.frame 0) K} {W : Opens X}

namespace Window
variable (S : Normalization (F.frame 0) K) (n : ℕ) (W : Opens X)

def err (t : Fin 2 → Window S n W) : X → ℂ :=
  S.edge (t 0).idx (t 1).idx - ((t 0).c - (t 1).c)

theorem err_good (t : Fin 2 → Window S n W) (p : part S n W t) :
    L.Good (err S n W t) p.val.val :=
  good_sub (S.regular _ _ ((t 0).sub p.val (p.property 0)) ((t 1).sub p.val (p.property 1)))
    (good_sub ((t 0).hol p.val (p.property 0)) ((t 1).hol p.val (p.property 1)))

theorem err_germ (t : Fin 2 → Window S n W) (p : part S n W t) (hx : p.val.val ∈ J.support) :
    germ L p.val.val (err S n W t) ∈ (J.atPoint p.val.val)^(n+1) := by
  obtain ⟨u,hu,eu⟩ := (t 0).center p.val (p.property 0) hx
  obtain ⟨v,hv,ev⟩ := (t 1).center p.val (p.property 1) hx
  unfold err
  rw [eu,ev]
  exact u.residual_mem v hx hu hv (S.small _ _ _ (u.sub hu) (v.sub hv))

abbrev residual (t : Fin 2 → Window S n W) : Sec L (part S n W t) :=
  ((edges S n W) - d (O (surface L W)) (patches S n W) 0 (correction S n W)) t

theorem err_eval (t : Fin 2 → Window S n W) (p : part S n W t) :
    pt L p (residual S n W t) = err S n W t p.val.val := by
  change (surface L W).value (U:=part S n W t) p (edges S n W t -
    d (O (surface L W)) (patches S n W) 0 (correction S n W) t) = _
  rw [map_sub,value,delta_pt]
  have ei := vertex_value S n W (t 0) ⟨p.val,p.property 0⟩
  have ej := vertex_value S n W (t 1) ⟨p.val,p.property 1⟩
  rw [err,Pi.sub_apply,Pi.sub_apply]
  apply congrArg (S.edge (t 0).idx (t 1).idx p.val.val - ·)
  exact (congrArg₂ (· - ·) ej ei).trans (by abel)

end Window
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
