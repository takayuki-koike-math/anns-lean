module

public import ANNS.ChapterIII.LeafSmooth
public import ANNS.ChapterIII.LeafManifoldTangent
public import ANNS.ChapterIII.LeviFlat
public import ANNS.ChapterIII.CurveTangent

/-! # ANNS III.2, pp.401–402. Levi distribution and the dimension-one endpoint -/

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

variable {M : Set X}

def SmoothHypersurface (A : Atlas X) (M : Set X) : Prop :=
  ∀ (a : Chart X), A.Admits a → ∀ y ∈ hypersurface a.e M,
    ∃ ρ, Defines (hypersurface a.e M) ⊤ ρ y

def Flat (A : Atlas X) (M : Set X) : Prop :=
  ∀ (a : Chart X), A.Admits a → LeviFlat (hypersurface a.e M)

def Involutive (A : Atlas X) (M : Set X) : Prop :=
  ∀ (a : Chart X), A.Admits a → InvolutiveOn (hypersurface a.e M)

theorem flat_iff (h : SmoothHypersurface A M) : Flat A M ↔ Involutive A M :=
  forall_congr' fun a ↦ forall_congr' fun ha ↦ flat_iff_involutive_on (h a ha)

theorem rank (h : SmoothHypersurface A M) {a : Chart X} (ha : A.Admits a)
    (x : X) (hx : x ∈ a.e.source) (hm : x ∈ M) :
    ∃ ρ, Defines (hypersurface a.e M) ⊤ ρ (a.e x) ∧
      Module.finrank ℝ (tangent ρ (a.e x)) + 2 = 2 * A.dim x := by
  obtain ⟨ρ,hr⟩ := h a ha (a.e x)
    ⟨a.e.map_source hx,show a.e.symm (a.e x) ∈ M by rwa [a.e.left_inv hx]⟩
  exact ⟨ρ,hr,(horizontal_rank (smooth_defines hr)).trans (by rw [Atlas.dim_eq ha hx])⟩

theorem Integral.point [ChartedSpace E L] [FiniteDimensional ℝ E] [PreconnectedSpace L]
    (h : Integral E A M ι 1) : Subsingleton L := by
  have ht : IsLocallyConstant (id : L → L) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    let s := (h.frame (m := 0) p).s
    have hp : p ∈ s.source := h.here p
    exact (s.open_source.eventually_mem hp).mono fun _ hz ↦ s.injOn hz hp (Subsingleton.elim _ _)
  exact ⟨fun x y ↦ ht.apply_eq_of_preconnectedSpace x y⟩

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
