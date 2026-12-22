module

public import ANNSUedaBridge.AffineExhaustion
public import ANNS.ChapterIII.ManifoldIdentity
public import ANNS.ChapterIII.PluriharmonicUniqueness

/-! # ANNS V.4.10. Holomorphic sections, Čech coboundaries and the zero graph. -/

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

def Bundle.HasSection (D : Bundle A B J) : Prop :=
  ∃ σ, A.Regular B σ ∧ RightInverse σ D.π

/-- The section formulation of the nonzero translation class. The signs
correspond to ρᵢⱼsⱼ − sᵢ = aᵢⱼ. -/
theorem Bundle.section_iff (D : Bundle A B J) : D.HasSection ↔
    ∃ s : J → X → ℂ, (∀ i x, x ∈ D.U i → A.Good (s i) x) ∧
      ∀ i j x, x ∈ D.U i → x ∈ D.U j → D.ρ i j x * s j x - s i x = D.a i j x := by
  constructor
  · rintro ⟨σ,hσ,hr⟩
    refine ⟨fun i => -(D.w i ∘ σ),?_,?_⟩
    · intro i x hi
      exact ((D.good i (σ x) (by rwa [hr x])).comp (hσ x)).negative
    intro i j x hi hj
    have e := D.transition (y := σ x) (i := i) (j := j) (by rwa [hr x]) (by rwa [hr x])
    change D.ρ i j x * (-D.w j (σ x)) - -D.w i (σ x) = _
    rw [hr x] at e
    rw [e]
    ring
  rintro ⟨s,hg,ht⟩
  choose k hk using D.covers
  let σ (x : X) := D.put (k x) x (-s (k x) x)
  have hr : RightInverse σ D.π := fun x => D.proj (hk x) _
  refine ⟨σ,?_,hr⟩
  intro x
  apply (D.lift (A.identity x) (hg _ _ (hk x)).negative (hk x)).congr
  filter_upwards [(D.U (k x)).isOpen.mem_nhds (hk x)] with t ht'
  have h : D.π (σ t) ∈ D.U (k x) := by rwa [hr]
  have he := D.recover h
  rw [D.transition h (j := k t) (by rw [hr];exact hk _),hr t,
    ← ht (k x) (k t) t ht' (hk t)] at he
  have hu : D.w (k t) (σ t) = -s (k t) t := D.coord (hk t) _
  rw [hu,show D.ρ (k x) (k t) t * -s (k t) t +
      (D.ρ (k x) (k t) t * s (k t) t - s (k x) t) = -s (k x) t by ring] at he
  exact he


variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable (p : Gauge D)

theorem section_at (hi : x ∈ D.U i) :
    A.RegularAt B p.center x ↔ A.Good (p.h i) x := by
  constructor
  · intro h
    have e := D.good i (p.center x) (by rwa [p.proj])
    apply (e.comp h).negative.congr
    filter_upwards [(D.U i).isOpen.mem_nhds hi] with t ht
    change -D.w i (p.center t) = _
    rw [p.center_value ht,D.coord ht,neg_neg]
  intro h
  apply (D.lift (A.identity x) h.negative hi).congr
  filter_upwards [(D.U i).isOpen.mem_nhds hi] with t ht using (p.center_value ht).symm

/-- The harmonic origins always define a continuous section. -/
theorem continuous_center : Continuous p.center := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := D.covers x
  have h := (p.prim.1 i _ hi).continuousAt.neg
  apply ((D.chart i).continuousAt_symm (D.member hi (-p.h i x))).comp
    (f := fun z => (z,-p.h i z)) (continuousAt_id.prodMk_nhds h) |>.congr
  filter_upwards [(D.U i).isOpen.mem_nhds hi] with t ht using (p.center_value ht).symm

end Gauge

end
end ANNS.ChapterV.Affine
