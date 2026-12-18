module

public import ANNS.ChapterIII.IsolatedZero

/-! # ANNS III.2.40. Dimension as the least number of equations, allowing the empty family -/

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

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

def EquationCounts (R : LocRingSpC) (x : R.space) (U : Opens R.space) : Set Value :=
  {k | ∃ n : ℕ, k = n ∧ ∃ V : Opens R.space, V ≤ U ∧ x ∈ V ∧
    ∃ s : Fin n → Sections R.space V, ZeroSet (R := R) s = {x}}

theorem least_equations (h : IsComplexSpace R) (hx : x ∈ U) :
    IsLeast (EquationCounts R x U) (localDim R x) := by
  refine ⟨isolated_exists h hx,?_⟩
  rintro _ ⟨n,rfl,V,_,hv,s,e⟩
  exact isolated_bound h s hv (by rw [Isolated,e])

theorem empty_equations (s : Fin 0 → Sections R.space U) :
    ZeroSet (R := R) s = (U : Set R.space) :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.choose,fun h ↦ ⟨h,fun i ↦ i.elim0⟩⟩

theorem zero_iff_isolated (h : IsComplexSpace R) (x : R.space) :
    localDim R x = 0 ↔ IsOpen ({x} : Set R.space) := by
  constructor
  · intro he
    obtain ⟨n,hn,V,_,_,s,e⟩ := isolated_exists h (show x ∈ (⊤ : Opens R.space) from trivial)
    have en : n = 0 := by exact_mod_cast hn.symm.trans he
    subst n
    rw [empty_equations] at e
    exact e ▸ V.isOpen
  intro ho
  let V : Opens R.space := ⟨{x},ho⟩
  let s : Fin 0 → Sections R.space V := Fin.elim0
  have e : ZeroSet (R := R) s = {x} := empty_equations s
  have hi := isolated_bound h s (show x ∈ V from rfl) (by rw [Isolated,e])
  exact le_antisymm (by simpa using hi) (nonneg R x)

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
