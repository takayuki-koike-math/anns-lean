module

public import ANNSUedaBridge.AffineOrder
public import ANNSUedaBridge.AffineStein
public import ANNSUedaBridge.AffineObstruction

/-! # ANNS V.4.10. Koike–Ueda in the coordinates of the given affine bundle. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open LinearPart
variable {L : HolBundle.Object A 1} {i j : J} {x : X} {y : Y}

open Plurisubharmonic AnalyticGeometry
namespace Presentation
variable {D : Presentation B J L}

structure Exhaustion (D : Presentation B J L) (f : Y → ℝ) : Prop where
  continuous : Continuous f
  psh : B.PshOn (Plane.ofReal f) univ
  proper : ∀ r : ℝ, IsCompact {y | f y ≤ r}
  smooth : ∃ K : Set Y, IsCompact K ∧ B.RealCOn ∞ f Kᶜ
  order : D.FirstOrder f

/-- V.4.10(ii), including the case of an identically minus-infinity germ. -/
def Rigidity (D : Presentation B J L) : Prop :=
  ∀ {C : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C]
    {e : Y → C}, Topology.IsEmbedding e →
    ∀ {V : Set C}, IsOpen V → (range e)ᶜ ⊆ V →
    ∀ {u : Y → WithBot ℝ}, B.PshOn u (e ⁻¹' V) → D.BelowFirst u →
    ∃ W : Set C, IsOpen W ∧ (range e)ᶜ ⊆ W ∧ W ⊆ V ∧
      ∃ M : WithBot ℝ, ∀ y, e y ∈ W → u y = M

structure Conclusion (D : Presentation B J L) (n : ℕ) : Prop where
  exhaustion : ∃ f, D.Exhaustion f
  rigid : D.Rigidity
  curve : n = 1 → (∃ f, D.Exhaustion f ∧ B.RealCOn ∞ f univ ∧
    B.StrictPshOn (Plane.ofReal f) univ) ∧ SteinSpace B.object
  high : 2 ≤ n → ¬ ∃ f, B.StrictPshOn (Plane.ofReal f) univ

variable [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler)

include hg

theorem exhaustion (D : Presentation B J L) (ht : Torsion L) :
    ∃ f, D.Exhaustion f := by
  obtain ⟨t⟩ := D.reduce g hg ht
  obtain ⟨p⟩ := t.unit.gauge g hg
  exact ⟨p.ψ,p.continuous,p.psh,p.compact,p.exhausts.smooth,
    Reduction.first (K := 0) p (fun _ => ⟨le_rfl,le_add_of_nonneg_right le_rfl⟩)⟩

theorem rigidity [ConnectedSpace X] (ht : Torsion L) (hn : ¬ D.HasSection) :
    D.Rigidity := by
  obtain ⟨t⟩ := D.reduce g hg ht
  intro C _ _ _ e he V ho hz u hu hs
  exact theorem_4_10_ii g hg (t.section_iff.not.mpr hn) he ho hz hu (t.below hs)

theorem curve [ConnectedSpace X] (ht : Torsion L) (hn : ¬ D.HasSection) (e : n = 1) :
    (∃ f, D.Exhaustion f ∧ B.RealCOn ∞ f univ ∧ B.StrictPshOn (Plane.ofReal f) univ) ∧
      SteinSpace B.object := by
  obtain ⟨t⟩ := D.reduce g hg ht
  obtain ⟨p⟩ := t.unit.gauge g hg
  obtain ⟨f,h,C,hC⟩ := p.curve (e ▸ b) (t.section_iff.not.mpr hn)
  exact ⟨⟨f,⟨h.continuous,h.psh,h.proper,h.smooth,Reduction.first p hC⟩,h.global,h.strict⟩,h.stein⟩

theorem high [Nonempty X] (D : Presentation B J L) (ht : Torsion L) (h : 2 ≤ n) :
    ¬ ∃ f, B.StrictPshOn (Plane.ofReal f) univ := by
  obtain ⟨t⟩ := D.reduce g hg ht
  exact theorem_4_10_iii_high g hg h t.unit

end Presentation

/-- ANNS V.4.10 (i)–(iii). The only conditions on the affine bundle
are torsion of the integral first Chern class of the associated line and
absence of a holomorphic section. -/
theorem theorem_4_10 [ConnectedSpace X] [T2Space X] [CompactSpace X]
    {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    {D : Presentation B J L} (ht : Torsion L) (hn : ¬ D.HasSection) :
    D.Conclusion n :=
  ⟨D.exhaustion g hg ht,Presentation.rigidity g hg ht hn,
    Presentation.curve g hg ht hn,D.high g hg ht⟩

end
end ANNS.ChapterV.Affine
