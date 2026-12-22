module

public import ANNS.ChapterIII.KazamaBarrier
public import ANNS.ChapterIII.OkaManifoldAtlas

/-! # ANNS III.2.205–209. Steinness of coordinate opens on a curve, without connectedness or boundary assumptions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open scoped Topology
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexTangent Kazama.Suspension
variable {Y : Type} [TopologicalSpace Y] {L : ComplexGeometry.Atlas Y} {W : Opens Y}

def PlaneOpen (L : ComplexGeometry.Atlas Y) (W : Opens Y) : Prop :=
  ∃ z : Y → ℂ, (∀ x ∈ W, L.Good z x) ∧ IsEmbedding (fun y : W => z y.val)

theorem PlaneOpen.of_chart {a : Chart Y} (ha : L.Admits a) (d : a.dim = 1)
    (k : (W : Set Y) ⊆ a.e.source) : PlaneOpen L W := by
  let _ : Unique (Fin a.dim) := by rw [d]; infer_instance
  have j : IsEmbedding (fun y : W => a.e y.val) :=
    a.e.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion k)
  exact ⟨fun y => a.e y default,fun x hx => Atlas.good_pi.mp (Atlas.good_chart ha (k hx)) _,
    (Homeomorph.piUnique (fun _ : Fin a.dim => ℂ)).isEmbedding.comp j⟩

theorem PlaneOpen.stein (s : IsComplexSpace L.object) (p : PlaneOpen L W) :
    SteinSpace (L.object.restrict W) := by
  obtain ⟨f,hf,k⟩ := p
  let F : W → ℂ := fun y => f y.val
  let R := L.object.restrict W
  have glob (g : Y → ℂ) (hg : ∀ y ∈ W, L.Good g y) :
      ∃ b : Sections R.space ⊤, ∀ x : W, R.value (U := ⊤) ⟨x,trivial⟩ b = g x.val := by
    obtain ⟨b,h⟩ := globalize (R := L.object) (W := W) (L.ofGood W g hg)
    exact ⟨b,fun x => (h x).trans (Atlas.value _ x)⟩
  constructor
  · intro K hK
    let H := HolomorphicHull R K
    have val (g : Y → ℂ) (hg : ∀ y ∈ W, L.Good g y) (r : ℝ)
        (b : ∀ y ∈ K, ‖g y.val‖ ≤ r) : ∀ y ∈ H, ‖g y.val‖ ≤ r := by
      obtain ⟨a,ha⟩ := glob g hg
      intro y hy
      rw [← ha y]
      exact hy a r fun x hx => (congrArg norm (ha x)).le.trans (b x hx)
    have c (z : ℂ) (hz : z ∉ range F) (x : Y) (hx : x ∈ W) :
        L.Good (fun y => (f y - z)⁻¹) x := by
      apply ((hf x hx).sub (Atlas.good_const z)).inv
      change f ((L.chart x).e.symm ((L.chart x).e x)) - z ≠ 0
      rw [(L.chart x).e.left_inv (L.mem x)]
      exact sub_ne_zero.mpr fun e => hz ⟨⟨x,hx⟩,e⟩
    obtain ⟨m,l⟩ := bounded_coordinate (K := K) (S := H) (D := range F) F k.continuous
      (mem_range_self) hK (val f hf) (fun z hz => val _ (c z hz))
    let g : ↥(closure (F '' H)) → ↥(range F) := Set.inclusion l
    let _ := isCompact_iff_compactSpace.mp m
    have e : Continuous (k.toHomeomorph.symm ∘ g) :=
      k.toHomeomorph.symm.continuous.comp (continuous_inclusion l)
    refine (isCompact_range e).of_isClosed_subset (hull_isClosed (Contraction.open_complex s W) K) ?_
    intro y hy
    exact ⟨⟨F y,subset_closure ⟨y,hy,rfl⟩⟩,k.toHomeomorph.symm_apply_apply y⟩
  intro x y h
  obtain ⟨g,hg⟩ := glob f hf
  exact ⟨g,fun e => h (k.injective ((hg x).symm.trans (e.trans (hg y))))⟩

end ANNS.ChapterIII.FiberExpansion
