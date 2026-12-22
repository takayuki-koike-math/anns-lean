module

public import ANNS.ChapterIII.SteinDolbeault
public import ANNS.ChapterIII.StrongCompleteStein
public import ANNS.ChapterIII.QConvexExhaustion

/-! # ANNS III.2.155. Strong 1-completeness, locally free sheaves, forms and currents -/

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

namespace CompleteDolbeault
open QConvexity
open AnalyticGeometry
open Coherence
set_option backward.defeqAttrib.useBackward true

open HolBundle HolBundle.Presentation HolBundle.Presentation.Dolbeault
open ANNS.NonnegativeCohomology
/-- The sheaf assertion of III.2.155 for all finite locally free modules.
    Neither the dimension nor the rank needs to be globally constant. -/
theorem theorem_2_155 {R : LocRingSpC} (m : IsComplexManifold R)
    (s : QComplete (example_2_31_i m) .strong 1)
    {M : SheafOfModules.{0} (structureSheaf R)}
    (l : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M) :
    Cartan.PositiveVanishing M :=
  Bump.complete_locally_free (example_2_31_i m) m ((strong_one_complete _).mp s) l

variable {A : Atlas X} [T2Space X] [SecondCountableTopology X]
    (b : A.Pure n) (s : QComplete (example_2_31_i A.manifold) .strong 1) {r p q : ℕ}

include s in
theorem stein : SteinSpace A.object :=
  Exhaustion.stein_of_complete _ ((strong_one_complete _).mp s)

include b s in
theorem theorem_2_155_forms (E : Object A r) (p q : ℕ) :
    Subsingleton (Dol E.data p (q+1)) :=
  SteinDolbeault.forms b (stein s) E p q

include b s in
theorem theorem_2_155_currents (E : Object A r) (p q : ℕ) :
    Subsingleton (DolK E.data p (q+1)) :=
  SteinDolbeault.currents b (stein s) E p q

include b s in
theorem solve (E : Object A r) (v : E.data.Form ⊤ p (q+1))
    (hv : E.data.dbar ⊤ p (q+1) v = 0) :
    ∃ u, E.data.dbar ⊤ p q u = v :=
  SteinDolbeault.solve b (stein s) E v hv

include b s in
theorem solve_currents (E : Object A r) (v : E.data.CurrentForm ⊤ p (q+1))
    (hv : E.data.currentDbar ⊤ p (q+1) v = 0) :
    ∃ u, E.data.currentDbar ⊤ p q u = v :=
  SteinDolbeault.solve_currents b (stein s) E v hv

end CompleteDolbeault

end ANNS.ChapterIII.ComplexGeometry
