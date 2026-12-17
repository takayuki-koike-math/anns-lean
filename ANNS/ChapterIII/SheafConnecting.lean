module

public import ANNS.ChapterIII.RealResolution
public import ANNS.ChapterIII.RealFormAcyclic
public import ANNS.ChapterII.CechDerivedBoundary

/-! # ANNS III.2.22. Connecting morphisms with an acyclic middle term -/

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

namespace RealComparison

variable {D : ShortComplex (AbSheaf X)} (h : D.ShortExact)

def sectionBoundary : S D.X₃.obj ⊤ →+ Hs D.X₁ 1 :=
  (connectingS h 0).comp
    (Sheaf.H.equiv₀ D.X₃ (isTerminalTop (α := Opens X))).symm.toAddMonoidHom

theorem section_kernel (z : S D.X₃.obj ⊤) :
    sectionBoundary h z = 0 ↔ ∃ u : S D.X₂.obj ⊤, D.g.hom.app (Opposite.op (⊤ : Opens X)) u = z := by
  let e := isTerminalTop (α := Opens X)
  change connectingS h 0 ((Sheaf.H.equiv₀ D.X₃ e).symm z) = 0 ↔ _
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := connectingS_kernel h _ hz
    exact ⟨_,(Sheaf.H.equiv₀_naturality e D.g y).trans
      ((congrArg (Sheaf.H.equiv₀ D.X₃ e) hy).trans (AddEquiv.apply_symm_apply _ _))⟩
  · rintro ⟨u,rfl⟩
    rw [← Sheaf.H.equiv₀_symm_naturality]
    exact connectingS_zero h _

theorem section_surjective (hm : ∀ w : Hs D.X₂ 1, w = 0) :
    Surjective (sectionBoundary h) := by
  intro z
  obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₁ h z (hm _) (n₀ := 0) rfl
  let e := isTerminalTop (α := Opens X)
  refine ⟨Sheaf.H.equiv₀ D.X₃ e y,?_⟩
  exact congrArg (connectingS h 0) (AddEquiv.symm_apply_apply _ _)

theorem positive_bijective (h₁ : ∀ w : Hs D.X₂ (k+1), w = 0)
    (h₂ : ∀ w : Hs D.X₂ (k+2), w = 0) :
    Bijective (connectingS h (k+1)) := by
  constructor
  · intro u v huv
    have he : connectingS h (k+1) (u-v) = 0 := by rw [map_sub,huv,sub_self]
    obtain ⟨w,hw⟩ := connectingS_kernel h _ he
    apply sub_eq_zero.mp
    rw [← hw,h₁ w,map_zero]
  · intro z
    exact Sheaf.H.longSequence_exact₁ h z (h₂ _) rfl

end RealComparison


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
