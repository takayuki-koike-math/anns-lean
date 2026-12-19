module

public import ANNS.ChapterIII.DistributionLocalHessian
public import ANNS.ChapterIII.SmoothLocalHessian

/-! # ANNS III.2.118. The semipositive case on a manifold in every coordinate system -/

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

namespace Distribution

open Plurisubharmonic.PotentialCurrent Positivity Hypersurface

def Semipositive (w : Sections A U 1 1) : Prop :=
  ∀ a ha, NonnegativeTests (a.dim-1) (coeff a ha w)

theorem psh_display {w : Sections A U 1 1} (hw : Closed w) (hr : bar w = w) (hp : Semipositive w)
    (a : (line A).Display) (ha : a.base ≤ U) (hx : x ∈ a.base) :
    ∃ T : Opens X,x ∈ (a.cut T).base ∧
      ∃ u : H a.dim → WithBot ℝ, Potential (a.cut T).domain u ∧
        (line A).restrictCurrent 1 1 ((a.cut_le T).trans ha) w =
          Complex.I • hessian (ofFunction (a.cut T)
            (Bidegree.regular MeasureTheory.volume (a.cut T).domain
              (lift (Plurisubharmonic.realValue u)))) := by
  have he := congrArg (coeff a ha) hr
  rw [coeff_bar] at he
  obtain ⟨D,hd,i,u,hu,e⟩ := Regularization.lemma_2_118_psh (a.to_domain hx)
    (S := coeff a ha w) ⟨typed a ha w,hw a ha,hp a ha,he⟩
  obtain ⟨T,hT,rfl⟩ := a.cut_domain_exists i hx hd
  refine ⟨T,hT,u,hu,?_⟩
  apply coefficient_injective (a.cut T)
  rw [cut_coeff a ha,map_smul,hessian,LinearMap.comp_apply,coeff_hol,coeff_anti,ofFunction_coeff]
  exact e

theorem local_psh (hx : x ∈ U) {w : Sections A U 1 1} (hw : Closed w) (hr : bar w = w)
    (hp : Semipositive w) :
    ∃ a : (line A).Display,x ∈ a.base ∧ ∃ i : a.base ≤ U,
      ∃ u : H a.dim → WithBot ℝ, Potential a.domain u ∧
        (line A).restrictCurrent 1 1 i w = Complex.I • hessian
          (ofFunction a (Bidegree.regular MeasureTheory.volume a.domain
            (lift (Plurisubharmonic.realValue u)))) := by
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  obtain ⟨T,hT,u,hu,e⟩ := psh_display hw hr hp (a.cut U) (a.cut_in U) ⟨ha,hx⟩
  exact ⟨_,hT,_,u,hu,e⟩

end Distribution

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
