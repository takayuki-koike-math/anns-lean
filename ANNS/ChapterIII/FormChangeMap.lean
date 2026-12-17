module

public import ANNS.ChapterIII.RealResolution

/-! # ANNS III.2.22. Coordinate expressions of an arbitrary holomorphic map -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable {B : Atlas Y} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation B W s)
    {F : Y ⟶ X} (hF : B.Regular A F) {y : Y}

namespace Display

variable {P Q} (a a' : Q.Display) (b b' : P.Display)

abbrev along (F : Y ⟶ X) (a : Q.Display) (b : P.Display) : H a.dim → H b.dim :=
  b.e ∘ F ∘ a.e.symm

theorem along_value (F : Y ⟶ X) (ha : y ∈ a.base) :
    along F a b (a.e y) = b.e (F y) := by
  simp only [along,Function.comp_apply,a.e.left_inv (a.source ha)]

include hF in
theorem along_analytic {z : H a.dim} (hz : z ∈ a.domain)
    (hb : F (a.e.symm z) ∈ b.base) : AnalyticAt ℂ (along F a b) z :=
  a.analytic hz ((Atlas.good_chart b.admitted (b.source hb)).comp (hF _))

include hF in
theorem along_substitution (e : MapsTo F a.base b.base) :
    Substitution (along F a b) a.domain b.domain :=
  ⟨fun _ hz ↦ along_analytic hF a b hz (e (a.from_domain hz)),
    fun _ hz ↦ b.to_domain (e (a.from_domain hz))⟩

include hF in
theorem along_at (ha : y ∈ a.base) (hb : F y ∈ b.base) :
    AnalyticAt ℂ (along F a b) (a.e y) := by
  apply along_analytic hF a b (a.to_domain ha)
  rwa [a.e.left_inv (a.source ha)]

end Display


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
