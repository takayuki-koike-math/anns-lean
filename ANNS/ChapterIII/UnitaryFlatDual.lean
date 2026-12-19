module

public import ANNS.ChapterIII.UnitaryFlatValues
public import ANNS.ChapterII.RankDescentTranspose

/-! # ANNS III.2.123. The dual unitary flat structure and conjugate matrices of values -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Flat
variable {M : Modules.Mod X.space.toRingedSpace}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
set_option maxHeartbeats 1920000

open scoped Matrix ComplexConjugate
variable {g k : Mat X r D} {e : Frames M r}

theorem of_transpose (h : OnOverlap X g) (p : k.val = g.valᵀ) :
    OnOverlap X k := by
  intro x
  obtain ⟨V,hx,l,u,hu⟩ := h x
  refine ⟨V,hx,l,⟨u.valᵀ,Matrix.transpose_mem_unitaryGroup_iff.mpr u.property⟩,?_⟩
  intro i j
  change X.space.presheaf.map (homOfLE l).op (k.val i j) =
    constant X V (u.val j i)
  rw [p]
  exact hu j i

theorem restrict (h : OnOverlap X g) (l : E ≤ D) : OnOverlap X (resGL l g) := by
  intro x
  obtain ⟨V,hx,k,u,hu⟩ := h ⟨x.val,l x.property⟩
  refine ⟨V ⊓ E,⟨hx,x.property⟩,inf_le_right,u,?_⟩
  intro i j
  rw [resGL_comp]
  have he := congrArg (X.space.presheaf.map
    (homOfLE (inf_le_left : V ⊓ E ≤ V)).op) (hu i j)
  rw [show constant X V = ANNS.ChapterII.Ringed.constants X.space X.scalar V from rfl,
    constants_res] at he
  have hs := resGL_comp (X := X.space.toRingedSpace)
    k (inf_le_left : V ⊓ E ≤ V) g
  rw [← hs]
  exact he

theorem compatible_dual (h : Compatible X e) : Compatible X e.dual := by
  intro i j
  have h' : OnOverlap X (e.transition.g j i
      (inf_le_right : e.U i ⊓ e.U j ≤ e.U j) inf_le_left) :=
    restrict (h j i) (le_inf inf_le_right inf_le_left)
  refine of_transpose (k := e.dual.transition.matrix i j) h' ?_
  rw [Frames.transition_g]
  exact Triv.dual_change (e.e i) (e.e j) inf_le_left inf_le_right

def Structure.dual (h : Structure X M r) : Structure X (InternalHom.dual M) r :=
  ⟨h.positive,h.frames.dual,compatible_dual h.compatible⟩

theorem dual (h : definition_2_123 X M r) :
    definition_2_123 X (InternalHom.dual M) r := ⟨h.some.dual⟩

theorem inverse_conjTranspose (g : LinearGroup r) (h : g.val ∈ unitaryGroup (Fin r) ℂ) :
    (g⁻¹).val = g.valᴴ := by
  calc
    (g⁻¹).val = (g⁻¹).val * (g.val * g.valᴴ) := by
      rw [show g.val * g.valᴴ = 1 from h.2, mul_one]
    _ = g.valᴴ := by rw [← mul_assoc,Units.inv_mul, one_mul]

theorem conjugate (g : LinearGroup r) (h : g.val ∈ unitaryGroup (Fin r) ℂ) (i j : Fin r) :
    (g⁻¹).valᵀ i j = conj (g.val i j) := by
  rw [inverse_conjTranspose g h]
  rfl

end Flat

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
