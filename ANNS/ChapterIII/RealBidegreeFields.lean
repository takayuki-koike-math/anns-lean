module

public import ANNS.ChapterIII.RealScalarDoubleLemma
public import ANNS.ChapterIII.ScalarZeroSection
public import ANNS.ChapterIII.RealPullDifferential
public import ANNS.ChapterIII.PullbackProjector

/-! # ANNS III.2.131. Bidegree projection of scalar real forms on the trivial line -/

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
set_option maxHeartbeats 365000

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

variable {k : ℕ} (v : (line A).RealForms ⊤ k) (a c : (line A).Display)

def col (p q : ℕ) : Column a.domain 1 := fun _ ↦ pick p q (v.val ⟨a,le_top⟩)

theorem pick_pull (h : a.base ≤ c.base) (p q : ℕ) :
    pick p q (v.val ⟨a,le_top⟩) =
      (a.substitution c h).pullForm (pick p q (v.val ⟨c,le_top⟩)) := by
  have he : v.val ⟨a,le_top⟩ = (a.substitution c h).pullForm (v.val ⟨c,le_top⟩) :=
    v.property.1 a c le_top le_top h
  rw [he]
  exact (a.substitution c h).pick_pull (v.property.2 ⟨c,le_top⟩).1 p q

theorem col_change (h : a.base ≤ c.base) (p q : ℕ) :
    col v a p q = (standard a).transform (standard c) h (col v c p q) := by
  funext i
  rw [Subsingleton.elim i 0,standard_form a c]
  exact pick_pull v a c h p q

def component (p q : ℕ) : Sections A ⊤ p q := by
  refine ⟨fun z ↦ z.val.transform (standard z.val) le_rfl (col v z.val p q),?_,?_⟩
  · intro x y hx hy h
    change x.transform (standard x) le_rfl (col v x p q) =
      x.transform y h (y.transform (standard y) le_rfl (col v y p q))
    rw [col_change v x y h,Display.transform_comp,Display.transform_comp]
  exact fun x _ i ↦ x.transform_degree (standard x) le_rfl (v := col v x p q)
    (fun _ ↦ pick_mem _ _ _) i

theorem component_coeff (p q : ℕ) :
    coeff a le_top (component v p q) = pick p q (v.val ⟨a,le_top⟩) :=
  (congrFun ((standard a).transform_self (col v (standard a) p q)) 0).trans
    ((congrFun (col_change v (standard a) a le_rfl p q) 0).trans
      (congrFun ((standard a).transform_self (col v a p q)) 0))

end Flatness

end Smooth

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
