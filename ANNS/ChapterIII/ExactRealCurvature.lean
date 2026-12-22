module

public import ANNS.ChapterIII.RealBidegreeFields
public import ANNS.ChapterIII.ChernRealPrimitive

/-! # ANNS III.2.131. The scalar (1,1)-component of the real Chern representative is real and exact when its class vanishes -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace Smooth

variable {b : A.Pure n} (g : Fundamental.Metric b)
set_option maxRecDepth 6800
open Bidegree.WithFrame.Connection


namespace Flatness
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 290000

variable [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1} (h : L.Metric)

variable (a : (line A).Display)

theorem pick_one {D : Opens (H n)} {v : Local D} (h : v ∈ totalDegree D 1) :
    pick 1 0 v + pick 0 1 v = v := by
  have hs := pick_sum h
  rw [Fin.sum_univ_two,add_comm] at hs
  exact hs

def curvature : Sections A ⊤ 1 1 := component (transfer L 2 (h.chernReal ⊤)) 1 1

theorem curvature_coeff :
    coeff a le_top (curvature h) = (transfer L 2 (h.chernReal ⊤)).val ⟨a,le_top⟩ :=
  (component_coeff _ a _ _).trans (pick_self (transfer_typed h a))

theorem curvature_real : bar (curvature h) = curvature h := by
  apply coeff_ext
  intro a ha
  rw [coeff_bar,curvature_coeff]
  exact ((transfer L 2 (h.chernReal ⊤)).property.2 ⟨a,ha⟩).2

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

theorem curvature_exact [T2Space X] [ParacompactSpace X]
    (hc : realC1 (X := TopCat.of X) L = 0) : Exact (curvature h) := by
  obtain ⟨u,hu⟩ := chern_exact h hc
  let v := transfer L 1 u
  refine ⟨component v 1 0,component v 0 1,?_⟩
  intro a ha
  rw [curvature_coeff,component_coeff,component_coeff,pick_one (v.property.2 ⟨a,le_top⟩).1,
    ← hu,transfer_d]
  rfl

theorem curvature_local (d : L.Display) :
    coeff (sameChart d) le_top (curvature h) = chernScale • h.lineTheta d :=
  (curvature_coeff h (sameChart d)).trans (transfer_read d (h.chernReal ⊤))

def DoubleLemma (A : Atlas X) : Prop :=
  ∀ w : Sections A ⊤ 1 1, Exact w → ∃ f : Sections A ⊤ 0 0, w = hessian f

theorem potential [T2Space X] [ParacompactSpace X] (dd : DoubleLemma A)
    (hc : realC1 (X := TopCat.of X) L = 0) :
    ∃ f : Sections A ⊤ 0 0, bar f = f ∧ curvature h = Complex.I • hessian f :=
  real_of_potential (curvature_real h) (dd _ (curvature_exact h hc))

end Flatness

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
