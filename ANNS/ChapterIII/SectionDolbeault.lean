module

public import ANNS.ChapterIII.DolbeaultKernel
public import ANNS.ChapterIII.ScalarBidegree

/-! # ANNS III.2.17. Holomorphic sections as the kernel in degree (0,0), including in variable dimension. -/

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

def functionEncoding : P.Encoding P 0 where
  read a x := LinearMap.pi fun i ↦
    (unitForm a.dim).comp ((LinearMap.proj i).comp (a.frame.read x))
  degree a _ _ _ _ := unitForm_type a.dim _
  transform a b x _ hb v i := by
    change unitForm a.dim (a.frame.read x v i) = ∑ j, a.coefficient b i j x •
      Bidegree.back _ (unitForm b.dim (b.frame.read x v j))
    rw [a.coefficient_formula b hb v i]
    simp only [map_sum,unitForm_apply,map_smul,map_one,smul_smul]
  adapted _ := True
  cover U x hx := by
    obtain ⟨a,ha⟩ := P.displays_cover x
    exact ⟨a.cut U,⟨ha,hx⟩,a.cut_in U,trivial⟩
  injective a _ x hx := by
    intro u v he
    have h : a.frame.read x u = a.frame.read x v := by
      funext i
      have e : unitForm a.dim (a.frame.read x u i) = unitForm a.dim (a.frame.read x v i) :=
        congrFun he i
      exact (Function.LeftInverse.injective (constant_unit a.dim)) e
    exact (Function.LeftInverse.injective (a.frame.write_read (a.valid hx))) h
  full a _ x hx v hv := by
    refine ⟨a.frame.write x (fun i ↦ constantPart a.dim (v i)),?_⟩
    funext i
    change unitForm a.dim (a.frame.read x (a.frame.write x _) i) = v i
    rw [a.frame.read_write (a.valid hx)]
    exact unit_constant (hv i)
  good a _ x hx u := by
    rw [a.frame.good_iff (a.valid hx),good_pi]
    constructor
    · intro h i d
      change A.Good (fun y ↦ d (unitForm a.dim (a.frame.read y (u y) i))) x
      simp only [unitForm_apply,map_smul]
      exact (h i).smul (good_const _)
    · intro h i
      exact (h i (constantPart a.dim)).congr
        (Eventually.of_forall fun _ ↦ constant_unit a.dim _)

def holomorphicKernel : P.sectionSheaf ≅ kernel (P.dolbeault 0 0) :=
  P.functionEncoding.kernelIso

def sectionKernel (U : Opens X) :
    ANNS.ChapterII.Ringed.Descent.Frame.sec P.sheaf U ≃+ P.Kernel U 0 :=
  P.functionEncoding.sections U

theorem sectionKernel_eval (u : P.HolSections U) (a : P.Display)
    (ha : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    Form.point (P.functionEncoding.toForm U u) a x i =
      a.frame.read x (u.val ⟨x,hu⟩) i • (1 : Bidegree.Alg a.dim) :=
  P.functionEncoding.toForm_apply _ a ha hu i

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
