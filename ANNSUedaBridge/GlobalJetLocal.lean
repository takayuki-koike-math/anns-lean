module

public import ANNSUedaBridge.GlobalJetCoefficient

/-! # ANNS IV.6.7. Representing leading coefficients on an open neighborhood. -/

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

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

variable (A : System C J Ω) (s : layer C n)

/-- A single ambient holomorphic quotient represents the leading coefficient
throughout a relative neighborhood, with no choice of a transverse derivative. -/
theorem near (p : C) (i : J) (hi : p.val ∈ A.domain i) :
    ∃ (V : Set X) (ho : IsOpen V) (_ : p.val ∈ V) (hs : V ⊆ A.domain i)
      (a : X → ℂ) (ha : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ a V),
      ∀ (q : C) (hq : q.val ∈ V), DividesAt s q (germ A.toCover i q.val (hs hq))
        (Main.scalarPointGerm _ ho a ha q.val hq) := by
  obtain ⟨r⟩ := s.val.exists_nearRepresentative ⟨p,trivial⟩
  let W := A.domain i ∩ r.domain
  have hw := (A.isOpen i).inter r.isOpen
  have hp : p.val ∈ W := ⟨hi,r.point_mem⟩
  have hg := (A.holomorphic i).mono (show W ⊆ A.domain i from inter_subset_left)
  have hf := r.holomorphic.mono (show W ⊆ r.domain from inter_subset_right)
  have he : Ideal.span {Main.scalarPointGerm W hw (A.coord i) hg p.val hp} = ideal C p.val :=
    A.generates i p.val ⟨p.property,hi⟩
  have hv : Main.scalarPointGerm W hw r.func hf p.val hp ∈ ideal C p.val ^ n := by
    obtain ⟨v,hv,e⟩ := representative s p
    have a : Ideal.Quotient.mk (ideal C p.val ^ (n+1))
        (Main.scalarPointGerm W hw r.func hf p.val hp) = ev p n s.val :=
      r.represents _ ⟨p.property,hp.2⟩
    have z := Ideal.pow_le_pow_right (Nat.le_succ _) (Ideal.Quotient.eq.mp (a.trans e.symm))
    exact ((ideal C p.val ^ n).sub_mem_iff_left hv).mp z
  obtain ⟨V,a,ho,hp',hs,ha,he'⟩ := exists_local_factor_of_center_power C W hw (A.coord i)
    r.func hg hf p.val hp he n hv
  refine ⟨V,ho,hp',hs.trans inter_subset_left,a,ha,?_⟩
  intro q hq
  unfold DividesAt
  refine (show Ideal.Quotient.mk _ (Main.scalarPointGerm r.domain r.isOpen r.func
    r.holomorphic q.val (hs hq).2) = ev q n s.val from
      r.represents _ ⟨q.property,(hs hq).2⟩).symm.trans (congrArg _ ?_)
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [ho.mem_nhds hq] with x hx using he' hx

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
