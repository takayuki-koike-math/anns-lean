module

public import ANNS.ChapterIII.FormEntries
public import ANNS.ChapterIII.TensorBundle

/-! # ANNS III.2.17. The scalar columns of a tensor in a local frame. -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)

namespace Display

variable {P} (a b : P.Display)

def extract (x : X) (i : Fin r) : W x ⊗[ℂ] V x →ₗ[ℂ] W x :=
  (TensorProduct.rid ℂ (W x)).toLinearMap.comp
    (TensorProduct.map LinearMap.id ((LinearMap.proj i).comp (a.frame.read x)))

theorem extract_pure (i : Fin r) (w : W x) (v : V x) :
    a.extract x i (w ⊗ₜ[ℂ] v) = a.frame.read x v i • w := by
  simp [extract]

theorem extract_change (hb : x ∈ b.base) (i : Fin r) (t : W x ⊗[ℂ] V x) :
    a.extract x i t = ∑ j, a.coefficient b i j x • b.extract x j t := by
  induction t using TensorProduct.inductionOn with
  | tmul w v =>
    rw [extract_pure,a.coefficient_formula b hb v i,Finset.sum_smul]
    simp only [extract_pure,smul_smul]
  | add _ _ hu hv => simp only [map_add,smul_add,Finset.sum_add_distrib,hu,hv]

def combine (x : X) (u : Fin r → W x) : W x ⊗[ℂ] V x :=
  ∑ i, u i ⊗ₜ[ℂ] a.frame.write x (Pi.single i 1)

theorem extract_combine (hx : x ∈ a.base) (u : Fin r → W x) (i : Fin r) :
    a.extract x i (a.combine x u) = u i := by
  simp [combine,extract_pure,a.frame.read_write (a.valid hx),Pi.single_apply]

theorem combine_extract (hx : x ∈ a.base) (t : W x ⊗[ℂ] V x) :
    a.combine x (fun i ↦ a.extract x i t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul w v =>
    have hs : ∑ i, (a.frame.read x v i) • (Pi.single i 1 : H r) = a.frame.read x v := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    simp only [combine,extract_pure,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,
      ← map_smul,← map_sum,hs,a.frame.write_read (a.valid hx)]
  | add _ _ hu hv =>
    simp only [combine,map_add,TensorProduct.add_tmul,Finset.sum_add_distrib] at *
    rw [hu,hv]

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
