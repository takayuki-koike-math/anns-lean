module

public import ANNSUedaBridge.FormalDiscTaylor
public import ANNSUedaBridge.FormalDiscAtOrigin

/-! # ANNS IV.2.10. Linear substitutions in analytic germs -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

abbrev E (d : ℕ) := Fin d → ℂ
abbrev G (d : ℕ) := GermRing (Fin d)

theorem to_zero (L : E n →L[ℂ] E m) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using (L.continuous.tendsto 0)

def substitute (L : E n →L[ℂ] E m) : G m →+* G n where
  toFun a := ⟨a.val.compTendsto L (to_zero L),by
    obtain ⟨f,hf,e⟩ := a.property
    refine ⟨f ∘ L,hf.comp_of_eq (L.analyticAt 0) (map_zero L),?_⟩
    rw [← e]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨f,_,e⟩ := a.property
    obtain ⟨g,_,h⟩ := b.property
    change (a.val + b.val).compTendsto L (to_zero L) =
      a.val.compTendsto L (to_zero L) + b.val.compTendsto L (to_zero L)
    rw [← e,← h]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨f,_,e⟩ := a.property
    obtain ⟨g,_,h⟩ := b.property
    change (a.val * b.val).compTendsto L (to_zero L) =
      a.val.compTendsto L (to_zero L) * b.val.compTendsto L (to_zero L)
    rw [← e,← h]
    rfl

theorem substitute_fun (L : E n →L[ℂ] E m) {f : E m → ℂ} {z : E n}
    (h : AnalyticAt ℂ f (L z)) :
    substitute L (Oka.germAt f (L z) h) =
      Oka.germAt (f ∘ L) z (h.comp (L.analyticAt z)) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun u => congrArg f (map_add L u z).symm

theorem substitute_value (L : E n →L[ℂ] E m) (a : G m) :
    value (substitute L a) = value a := by
  obtain ⟨f,hf,rfl⟩ := Oka.exists_germAt_representative a (L 0)
  rw [substitute_fun,Oka.germAt_value,Oka.germAt_value]
  rfl

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
