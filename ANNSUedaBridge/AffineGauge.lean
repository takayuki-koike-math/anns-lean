module

public import ANNSUedaBridge.AffineBundle

/-! # ANNS V.4.10. The distinguished section and the invariant radius. -/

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

/-- Affine harmonic origins, without changing the original trivializations.
The local section has coordinate −hᵢ. -/
structure Gauge (D : Bundle A B J) where
  h : J → X → ℂ
  prim : Primitive A D.U D.ρ D.a h

theorem Bundle.gauge (D : Bundle A B J) [T2Space X] [CompactSpace X]
    {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler) : Nonempty (Gauge D) :=
  (D.primitive g hg).elim fun h hh => ⟨⟨h,hh⟩⟩

variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable (p : Gauge D)

def q (i : J) (y : Y) := D.w i y + p.h i (D.π y)

def ψ (y : Y) : ℝ := ‖p.q (D.covers (D.π y)).choose y‖

theorem overlap (hi : D.π y ∈ D.U i) (hj : D.π y ∈ D.U j) :
    p.q i y = D.ρ i j (D.π y) * p.q j y := by
  unfold q
  rw [D.transition hi hj,← p.prim.2 _ _ _ hi hj]
  ring

theorem local_value (hi : D.π y ∈ D.U i) : p.ψ y = ‖p.q i y‖ := by
  unfold ψ
  rw [p.overlap (D.covers (D.π y)).choose_spec hi,norm_mul,
    D.flat.unit _ _ _ (D.covers (D.π y)).choose_spec hi,one_mul]

theorem coord_value (hi : x ∈ D.U i) (z : ℂ) :
    p.ψ (D.put i x z) = ‖z + p.h i x‖ := by
  rw [p.local_value (i := i) (by rwa [D.proj hi])]
  unfold q
  rw [D.proj hi,D.coord hi]

theorem local_eq (hi : D.π y ∈ D.U i) :
    p.ψ =ᶠ[𝓝 y] fun z => ‖p.q i z‖ := by
  filter_upwards [D.reg.continuous.continuousAt.preimage_mem_nhds
    ((D.U i).isOpen.mem_nhds hi)] with z hz using p.local_value (i := i) hz

theorem pluri (hi : D.π y ∈ D.U i) : B.PluriharmonicAt (p.q i) y :=
  (D.good i y hi).pluri.add ((p.prim.1 i _ hi).comp (D.reg y))

theorem continuous : Continuous p.ψ := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨i,hi⟩ := D.covers (D.π y)
  exact (p.pluri hi).continuousAt.norm.congr (p.local_eq hi).symm

theorem nonneg (y : Y) : 0 ≤ p.ψ y := norm_nonneg _

theorem onto (x : X) {r : ℝ} (hr : 0 ≤ r) : ∃ y, D.π y = x ∧ p.ψ y = r := by
  obtain ⟨i,hi⟩ := D.covers x
  exact ⟨_,D.proj hi ((r : ℂ) - p.h i x),by
    rw [p.coord_value hi,sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hr]⟩

theorem unique (a b : Y) (e : D.π a = D.π b) (ha : p.ψ a = 0) (hb : p.ψ b = 0) :
    a = b := by
  obtain ⟨i,hi⟩ := D.covers (D.π b)
  have h : D.π a ∈ D.U i := e.symm ▸ hi
  rw [p.local_value h,norm_eq_zero] at ha
  rw [p.local_value hi,norm_eq_zero] at hb
  unfold q at ha hb
  rw [e] at ha
  have he := add_right_cancel (ha.trans hb.symm)
  exact (D.recover h).symm.trans (by rw [he,e,D.recover hi])

def center (x : X) : Y := (p.onto x le_rfl).choose

theorem proj (x : X) : D.π (p.center x) = x := (p.onto x le_rfl).choose_spec.1
theorem zero (x : X) : p.ψ (p.center x) = 0 := (p.onto x le_rfl).choose_spec.2

theorem center_value (hi : x ∈ D.U i) : p.center x = D.put i x (-p.h i x) :=
  p.unique _ _ ((p.proj x).trans (D.proj hi _).symm) (p.zero x)
    (by rw [p.coord_value hi,neg_add_cancel,norm_zero])

theorem graph : p.ψ ⁻¹' {0} = range p.center := by
  ext z
  exact ⟨fun h => ⟨D.π z,p.unique _ _ (p.proj _) (p.zero _) h⟩,
    by rintro ⟨x,rfl⟩; exact p.zero x⟩

end Gauge

end
end ANNS.ChapterV.Affine
