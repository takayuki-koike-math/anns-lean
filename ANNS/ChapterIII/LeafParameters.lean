module

public import ANNS.ChapterIII.LeafTransitions

/-! # ANNS III.2.10. Turn real parameters into a holomorphic leaf chart -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable {M : Set X} {a : OpenPartialHomeomorph L E} {b : OpenPartialHomeomorph X (H n)}
    {P : H n →L[ℂ] H m}

/-- All points of the leaf in the coordinate domain. No topology induced
from the ambient manifold is assumed on the leaf. -/
def parameterSet (a : OpenPartialHomeomorph L E) (b : OpenPartialHomeomorph X (H n))
    (ι : L → X) : Set E := a.target ∩ a.symm ⁻¹' (ι ⁻¹' b.source)

def hypersurface (b : OpenPartialHomeomorph X (H n)) (M : Set X) : Set (H n) :=
  b.target ∩ b.symm ⁻¹' M

omit [NormedSpace ℝ E] in
theorem parameter_mem (ha : p ∈ a.source) (hb : ι p ∈ b.source) :
    a p ∈ parameterSet a b ι :=
  ⟨a.map_source ha,by change ι (a.symm (a p)) ∈ b.source; rwa [a.left_inv ha]⟩

theorem projected_chart [FiniteDimensional ℝ E]
    (hi : Continuous ι) (ha : p ∈ a.source) (hb : ι p ∈ b.source) (had : A.Admits ⟨n,b⟩)
    (ht : ∀ u ∈ parameterSet a b ι,
      HorizontalAt (hypersurface b M) (b ∘ ι ∘ a.symm) u)
    (hp : Bijective (fderiv ℝ (P ∘ b ∘ ι ∘ a.symm) (a p))) :
    ∃ c : LeafChart A ι n m, p ∈ c.s.source ∧ c.ambient = b ∧ c.P = P ∧
      ∃ s : OpenPartialHomeomorph E (H m), c.s = a.trans s ∧
        (∀ u ∈ s.source, ContDiffAt ℝ ∞ s u) ∧
        (∀ z ∈ s.target, ContDiffAt ℝ ∞ s.symm z) := by
  have ho : IsOpen (parameterSet a b ι) := a.symm.isOpen_inter_preimage (b.open_source.preimage hi)
  obtain ⟨s,he,hu,hd,hs,hr,_,_,hc⟩ :=
    mini_exercise_2_10_ii (parameter_mem ha hb) ho ht hp
  have into : MapsTo ι (a.trans s).source b.source := by
    intro q hq
    have h : ι (a.symm (a q)) ∈ b.source := (hd hq.2).2
    rwa [a.left_inv hq.1] at h
  have pr : EqOn (P ∘ b ∘ ι) (a.trans s) (a.trans s).source := by
    intro q hq
    change P (b (ι q)) = s (a q)
    rw [he]
    simp only [Function.comp_apply,a.left_inv hq.1]
  exact ⟨⟨b,had,P,a.trans s,into,pr,fun z hz ↦ hc z hz.1⟩,⟨ha,hu⟩,rfl,rfl,s,rfl,hs,hr⟩

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
