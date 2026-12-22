module

public import ANNSUedaBridge.SelectedWindows
public import ANNSUedaBridge.ClosedEquations

/-! # ANNS IV.2.27. Čech correction equations on fixed open sets. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

variable {D : Panels C} {A : Cover C J Ω}
namespace Selection
variable (S : D.Selection A)

abbrev Vertices := ∀ a : S.val, space (S.window a)
abbrev Factors := ∀ a b : S.val, space (S.window a ⊓ S.window b)
abbrev Triples := D.cycles × S.Vertices × S.Factors

def row (a : S.val) (x : X) (hx : x ∈ S.window a) : S.Triples →L[ℂ] ℂ where
  toFun v := ev x hx (v.2.1 a)
  map_add' u v := map_add (ev x hx) (u.2.1 a) (v.2.1 a)
  map_smul' z u := map_smul (ev x hx) z (u.2.1 a)
  cont := (ev x hx).continuous.comp ((continuous_apply a).comp
    (continuous_fst.comp continuous_snd))

def factor (a b : S.val) (x : X) (ha : x ∈ S.window a) (hb : x ∈ S.window b) :
    S.Triples →L[ℂ] ℂ where
  toFun v := ev (U := S.window a ⊓ S.window b) x ⟨ha,hb⟩ (v.2.2 a b)
  map_add' u v := map_add (ev (U := S.window a ⊓ S.window b) x ⟨ha,hb⟩) (u.2.2 a b) (v.2.2 a b)
  map_smul' z u := map_smul (ev (U := S.window a ⊓ S.window b) x ⟨ha,hb⟩) z (u.2.2 a b)
  cont := (ev (U := S.window a ⊓ S.window b) x ⟨ha,hb⟩).continuous.comp
    ((continuous_apply b).comp ((continuous_apply a).comp (continuous_snd.comp continuous_snd)))

def edge (a b : S.val) (x : X) (ha : x ∈ S.window a) (hb : x ∈ S.window b) :
    S.Triples →L[ℂ] ℂ :=
  ((D.atPoint (S.idx a) (S.idx b) x (S.le a ha) (S.le b hb)).comp D.cycles.subtypeL).comp
    (ContinuousLinearMap.fst ℂ D.cycles (S.Vertices × S.Factors))

abbrev Tests := Σ a b : S.val, ↥(S.window a ⊓ S.window b : Opens X)

/-- bᵢ - cᵢⱼ - bⱼ = wᵢⁿ⁺¹ hᵢⱼ, with all unknowns holomorphic on fixed open sets. -/
def equation (n : ℕ) (t : S.Tests) : S.Triples →L[ℂ] ℂ :=
  let a := t.1
  let b := t.2.1
  let x := t.2.2
  let u := S.row a x x.property.1
  let v := S.edge a b x x.property.1 x.property.2
  let w := S.row b x x.property.2
  let c := S.factor a b x x.property.1 x.property.2
  let z := (A.coord (S.chart a) x)^(n+1)
  { toFun := fun h => u h - v h - w h - z * c h
    map_add' := by
      intro r s
      simp only [map_add,mul_add]
      abel
    map_smul' := by
      intro r s
      simp only [map_smul,smul_eq_mul,RingHom.id_apply]
      ring
    cont := ((u.continuous.sub v.continuous).sub w.continuous).sub
      (continuous_const.mul c.continuous) }

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
