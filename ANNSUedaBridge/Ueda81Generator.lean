module

public import ANNSUedaBridge.Ueda81Frames

/-! # ANNS IV.8.1. Any local lift of the given conormal basis generates the actual ideal. -/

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
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData

variable {D : FlatData C J} (p : C)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem vanish_at {v : Stalk p.val} (hv : v ∈ ideal C p.val) :
    holomorphicValue 𝓘(ℂ, ℂ × ℂ) p.val (mem_singleton _) v = 0 :=
  (mem_holomorphicVanishingIdeal _ _).mp
    (centerStalkIdeal_le_maximal _ _ _ p.property hv) _ (mem_singleton _)

/-- An elementary rank-one Nakayama argument at the point, applied to
an arbitrary representative of the image of the conormal frame. -/
theorem first_generator (hs : Smooth C) [T2Space X] (hc : IsCompact C)
    (i : J) (hi : p ∈ D.line.patches C i) (f : Stalk p.val)
    (he : Ideal.Quotient.mk (ideal C p.val ^ 2) f = (D.first.part i).val ⟨p,hi⟩) :
    Ideal.span {f} = ideal C p.val := by
  have h0 : Ideal.Quotient.mk (ideal C p.val ^ (0+1)) f = 0 :=
    (congrArg (pointTruncate (E := ℂ × ℂ) C (Nat.zero_le 1) p) he).trans
      (D.vanishes i p hi)
  have hf : f ∈ ideal C p.val := by
    simpa only [zero_add,pow_one] using Ideal.Quotient.eq_zero_iff_mem.mp h0
  let : (ideal C p.val).IsPrincipal :=
    Ueda.Oka.curve_stalk_principal C (hs.reduced hc.isClosed) p.val p.property
  obtain ⟨g,hg⟩ := Submodule.IsPrincipal.principal (ideal C p.val)
  have hmem : g ∈ ideal C p.val := by rw [hg]; exact Ideal.subset_span (mem_singleton _)
  obtain ⟨b,hb⟩ := D.spans i p hi g hmem
  rw [← he,← map_mul,Ideal.Quotient.eq] at hb
  rw [hg,Ideal.span_singleton_pow] at hb
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hb
  have hu : IsUnit (1 - g * a) := by
    apply isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, ℂ × ℂ) p.val
    rw [map_sub,map_one,map_mul,vanish_at p hmem,zero_mul,sub_zero]
    exact one_ne_zero
  have e : (1 - g * a) * g = b * f := by
    calc
      _ = g - g^2 * a := by ring
      _ = _ := by rw [← ha,sub_sub_cancel]
  refine le_antisymm (Ideal.span_le.mpr (singleton_subset_iff.mpr hf)) ?_
  rw [hg,Ideal.span_le,singleton_subset_iff]
  obtain ⟨d,hd⟩ := hu.exists_left_inv
  rw [← one_mul g,← hd,mul_assoc,e]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (mem_singleton _)))

theorem DefiningJet.generates [T2Space X] (s : D.DefiningJet n)
    (hs : Smooth C) (hc : IsCompact C)
    (i : J) (hi : p ∈ D.line.patches C i) (f : Stalk p.val)
    (he : Ideal.Quotient.mk (ideal C p.val ^ (n+1+1)) f = (s.image.part i).val ⟨p,hi⟩) :
    Ideal.span {f} = ideal C p.val := by
  apply first_generator (D := D) p hs hc i hi f
  have e := congrArg (fun u : D.line.JetSection C 1 => (u.part i).val ⟨p,hi⟩) s.first_eq
  exact (congrArg (pointTruncate (E := ℂ × ℂ) C (Nat.succ_pos n) p) he).trans e

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
