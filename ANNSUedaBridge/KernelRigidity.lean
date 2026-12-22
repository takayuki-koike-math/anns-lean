module

public import ANNSUedaBridge.KernelIntersection

/-! # ANNS IV.6.12. Finite global algebras have finitely many characters. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard

open Line.GlobalJet

open scoped Line.GlobalJet

/-- Evaluation on the reduced center is a character of the global algebra. -/
def character (p : C) : Space C 0 →ₐ[ℂ] ℂ :=
  { (pointValue (E := ℂ × ℂ) C 0 p).comp (ev p 0) with commutes' := fun _ => rfl }

/-- Finiteness of degree-zero global sections alone suffices for rigidity. -/
theorem rigid_of_finite (hf : FiniteDimensional ℂ (Space C 0)) : Rigid C := by
  intro u p
  let Z := range (fun χ : Space C 0 →ₐ[ℂ] ℂ => χ u)
  have hZ : Z.Finite := finite_range _
  have hz (q : C) : reducedValue u q.val ∈ Z :=
    ⟨character q,(reduced_at u q).symm⟩
  obtain ⟨r⟩ := u.exists_nearRepresentative ⟨p,trivial⟩
  have he := near_value u p r p.val ⟨p.property,r.point_mem⟩
  have ho := r.isOpen.mem_nhds r.point_mem
  have hp : (Z \ {reducedValue u p.val})ᶜ ∈ 𝓝 (r.func p.val) :=
    (show (Z \ {reducedValue u p.val}).Finite from hZ.sdiff).isClosed.isOpen_compl.mem_nhds (fun h => h.2 he)
  have hn := (r.holomorphic.continuousOn.continuousAt ho).preimage_mem_nhds hp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ho,
    mem_nhdsWithin_of_mem_nhds hn] with x hx hd h
  have e := near_value u p r x ⟨hx,hd⟩
  by_contra hne
  exact h ⟨e.symm ▸ hz ⟨x,hx⟩,fun eh => hne (e.symm.trans eh)⟩

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
