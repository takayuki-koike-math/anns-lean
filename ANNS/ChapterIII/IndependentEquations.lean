module

public import ANNS.ChapterIII.SubmanifoldMaps
public import ANNS.ChapterIII.IndependentComponents
public import ANNS.ChapterIII.SubmersionForm

/-! # ANNS III.2.7. The equivalent description by independent holomorphic equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

/-- The equations are tested as germs and their *scalar* differentials are independent
at the given zero. No choice of a minor or of a fixed codimension is required. -/
def IndependentEquations (A : Atlas X) {S : Set X} (p : S) (r : ℕ) : Prop :=
  ∃ a : Chart X, A.Admits a ∧ p.val ∈ a.e.source ∧ ∃ f : H a.dim → H r,
    AnalyticAt ℂ f (a.e p.val) ∧
    LinearIndependent ℂ (fun j : Fin r ↦
      (fderiv ℂ (fun z ↦ f z j) (a.e p.val)).toLinearMap) ∧
    ∀ᶠ x in 𝓝 p.val, x ∈ S ↔ f (a.e x) = 0

theorem Slice.Frame.equations (a : Slice.Frame A p m r) : IndependentEquations A p r := by
  refine ⟨a.outer,a.admitted,a.mem,last m r,(last m r).analyticAt _,?_,?_⟩
  · apply (independent_differentials (last m r).differentiableAt).mpr
    rw [(last m r).hasFDerivAt.fderiv]
    exact Slice.surjective m r
  · exact (a.e.open_source.eventually_mem a.mem).mono a.locus

theorem IndependentEquations.frame (h : IndependentEquations A p r) :
    ∃ m, A.dim p.val = m+r ∧ Nonempty (Slice.Frame A p m r) := by
  obtain ⟨a,ha,hp,f,hf,hi,hs⟩ := h
  have h0 := hs.self_of_nhds.mp p.property
  have hD : ∀ᶠ z in 𝓝 (a.e p.val), a.e.symm z ∈ S ↔ f z = 0 := by
    filter_upwards [(a.e.tendsto_symm hp).eventually hs,
      a.e.open_target.eventually_mem (a.e.map_source hp)] with z hz hv
    rwa [a.e.right_inv hv] at hz
  obtain ⟨m,he,φ,hφ,hU,hz,hu,hv,hl⟩ := submersion_form hf
    ((independent_differentials hf.differentiableAt).mp hi) h0 hD
  refine ⟨m,(Atlas.dim_eq ha hp).trans he,⟨a.e.trans φ,ha.post hu hv,⟨hp,hφ⟩,hz,?_⟩⟩
  intro x hx
  have hy : a.e.symm (a.e x) ∈ S ↔ f (a.e x) = 0 := hU hx.2
  rw [a.e.left_inv hx.1] at hy
  change x ∈ S ↔ last m r (φ (a.e x)) = 0
  rw [hl,hy]

theorem definition_2_7 :
    IsSubmanifold A S ↔ IsClosed S ∧ ∀ p : S, ∃ r, IndependentEquations A p r := by
  constructor
  · intro h
    exact ⟨h.closed,fun p ↦ ⟨_,(h.frame p).equations⟩⟩
  · rintro ⟨hc,he⟩
    refine ⟨hc,fun p ↦ ?_⟩
    obtain ⟨r,hr⟩ := he p
    obtain ⟨m,_,hm⟩ := hr.frame
    exact ⟨m,r,hm⟩

end ANNS.ChapterIII.ComplexGeometry
