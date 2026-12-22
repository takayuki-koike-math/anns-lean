module

public import ANNSUedaBridge.FrameTerm

/-! # ANNS IV.8.7. Lift any global section supported in one homogeneous degree. -/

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

variable (A : System C J Ω) (s : layer C k)
variable [T2Space X] (h : interior C = ∅) (hc : IsCompact C)
    (hr : ReducedAnalyticCurve C)

include h hc hr

theorem raise_term (ha : A.Order n) (hn : 0 < n) (hkn : k ≤ n) :
    ∃ t : Space C n, down C hkn t = s.val := by
  let f (p : (⊤ : Opens C)) := monomial A s n p.val
  have hreg : (localPredicate (E := ℂ × ℂ) C n).pred (U := ⊤) f := by
    apply Infinitesimal.of_local
    intro p
    obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers p.val.property)
    obtain ⟨D,ho,hp,hd,he⟩ := near_constant A s h hc hr (ha.mono hn) p.val i hi
    let c := leading A p.val i hi s
    have hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun x => A.coord i x ^ k * c) D :=
      (((A.holomorphic i).mono hd).pow _).mul contMDiffOn_const
    refine ⟨D,ho,_,hf,?_⟩
    have hcont : Continuous (fun q : (⊤ : Opens C) => (q.val : X)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    filter_upwards [hcont.continuousAt.eventually (ho.mem_nhds hp)] with q hq
    refine ⟨hq,?_⟩
    unfold f
    rw [monomial_eq A s h ha hn q.val i (hd hq),term,he _ _ hq]
    apply congrArg (Ideal.Quotient.mk _)
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall (fun _ => rfl)
  refine ⟨⟨f,hreg⟩,?_⟩
  apply ext
  intro p
  obtain ⟨i,hi⟩ := mem_iUnion.mp (A.covers p.property)
  rw [ev_down,constant_leading_germ A s h hc hr (ha.mono hn) p i hi]
  change pointTruncate (E := ℂ × ℂ) C hkn p (monomial A s n p) = _
  rw [monomial_eq A s h ha hn p i hi]
  rfl

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
