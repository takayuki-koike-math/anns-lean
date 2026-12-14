module

public import ANNS.ChapterI.UnboundedOperators
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # ANNS I.6.17–18: von Neumann adjoints

Adjoints have their actual subspace domains. All operator theorems carry the density
hypothesis explicitly. The closure bar on the last range in I.6.18 is retained.
-/

@[expose] public section

open Set Topology
open scoped InnerProductSpace LinearPMap ComplexConjugate

namespace ANNS.Operator

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The graph adjoint reverses inclusion. -/
theorem graph_adjoint_antitone {G H : Submodule ℂ (X × Y)} (h : G ≤ H) :
    H.adjoint ≤ G.adjoint := by
  intro p hp
  rw [Submodule.mem_adjoint_iff] at hp ⊢
  exact fun x y hxy ↦ hp x y (h hxy)

/-- A subspace is contained in its double graph adjoint. -/
theorem le_graph_adjoint_adjoint (G : Submodule ℂ (X × Y)) : G ≤ G.adjoint.adjoint := by
  intro p hp
  rw [Submodule.mem_adjoint_iff]
  intro y x hxy
  have h := (G.mem_adjoint_iff (y, x)).mp hxy p.1 p.2 hp
  apply sub_eq_zero.mpr
  rw [← inner_conj_symm x p.1, ← inner_conj_symm y p.2]
  exact congrArg (starRingEnd ℂ) (sub_eq_zero.mp h).symm

/-- A closed subspace of the product Hilbert space equals its double graph adjoint. -/
theorem graph_adjoint_adjoint [CompleteSpace X] [CompleteSpace Y]
    (G : Submodule ℂ (X × Y)) (hG : IsClosed (G : Set (X × Y))) :
    G.adjoint.adjoint = G := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm
  let L := G.map e.toLinearMap
  have hL : IsClosed (L : Set (Hilbert.Sum X Y)) := e.toHomeomorph.isClosed_image.mpr hG
  let : CompleteSpace L := hL.completeSpace_coe
  apply le_antisymm _ (le_graph_adjoint_adjoint G)
  intro p hp
  have hz : WithLp.toLp 2 p ∈ Lᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro q hq
    have hqa : ((WithLp.ofLp q).2, -(WithLp.ofLp q).1) ∈ G.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro a b hab
      have h := (L.mem_orthogonal q).mp hq (e (a, b)) ⟨(a, b), hab, rfl⟩
      change inner ℂ a (WithLp.ofLp q).1 + inner ℂ b (WithLp.ofLp q).2 = 0 at h
      simpa only [inner_neg_right, sub_neg_eq_add, add_comm] using h
    have h := (G.adjoint.mem_adjoint_iff p).mp hp _ _ hqa
    change inner ℂ (WithLp.ofLp q).1 p.1 + inner ℂ (WithLp.ofLp q).2 p.2 = 0
    simpa only [inner_neg_left, sub_eq_add_neg, ← neg_add, neg_eq_zero] using h
  rw [L.orthogonal_orthogonal] at hz
  obtain ⟨z, hzg, hz⟩ := hz
  have he : z = p := congrArg WithLp.ofLp hz
  exact he ▸ hzg

variable [CompleteSpace X]

/-- The kernel of the adjoint is the orthogonal complement of the original range. -/
theorem ker_adjoint (T : Map X Y) (hd : Dense (T.domain : Set X)) :
    T.adjoint.ker = T.toFun.rangeᗮ := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hyz, hz⟩ := LinearPMap.mem_ker_iff.mp hy
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    have h := (LinearPMap.adjoint_isFormalAdjoint hd).symm x z
    rw [hz, inner_zero_right] at h
    exact hyz ▸ h
  · intro hy
    have he (x : T.domain) : inner ℂ y (T x) = 0 :=
      (T.toFun.range.mem_orthogonal' y).mp hy _ ⟨x, rfl⟩
    have hm : y ∈ T.adjoint.domain :=
      T.mem_adjoint_domain_of_exists y ⟨0, fun x ↦ by simp [he x]⟩
    apply LinearPMap.mem_ker_iff.mpr
    refine ⟨⟨y, hm⟩, rfl, ?_⟩
    exact LinearPMap.adjoint_apply_eq hd _ (fun x ↦ by simp [he x])

variable [CompleteSpace Y]

/-- The adjoint of a closed densely defined operator is densely defined. -/
theorem adjoint_dense (T : Map X Y) (hd : Dense (T.domain : Set X)) (hc : T.IsClosed) :
    Dense (T.adjoint.domain : Set Y) := by
  have hzero : T.adjoint.domainᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hg : (0, y) ∈ T.graph.adjoint.adjoint := by
      rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
      intro a b hab
      have ha := LinearPMap.mem_domain_of_mem_graph hab
      simp only [inner_zero_right, (T.adjoint.domain.mem_orthogonal y).mp hy a ha, sub_self]
    rw [graph_adjoint_adjoint T.graph hc] at hg
    exact T.graph_fst_eq_zero_snd hg rfl
  intro y
  change y ∈ T.adjoint.domain.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hzero, Submodule.bot_orthogonal_eq_top]
  trivial

/-- The double adjoint of a closed densely defined operator is the original operator. -/
theorem adjoint_adjoint (T : Map X Y) (hd : Dense (T.domain : Set X)) (hc : T.IsClosed) :
    T.adjoint.adjoint = T := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (adjoint_dense T hd hc),
    LinearPMap.adjoint_graph_eq_graph_adjoint hd, graph_adjoint_adjoint T.graph hc]

/-- The second range/kernel identity has a closure, as printed in I.6.18. -/
theorem orthogonal_ker (T : Map X Y) (hd : Dense (T.domain : Set X)) (hc : T.IsClosed) :
    T.kerᗮ = T.adjoint.toFun.range.topologicalClosure := by
  have h := ker_adjoint T.adjoint (adjoint_dense T hd hc)
  rw [adjoint_adjoint T hd hc] at h
  rw [h, Submodule.orthogonal_orthogonal_eq_closure]

end ANNS.Operator

namespace ANNS.ChapterI

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X]

/-- I.6.17: the domain of the von Neumann adjoint, in ANNS's inner-product convention. -/
theorem definition_6_17_domain (T : Operator.Map X Y) (y : Y) :
    y ∈ T.adjoint.domain ↔ Continuous (fun x : T.domain ↦ Hilbert.innerANNS (T x) y) :=
  Iff.rfl

/-- I.6.17: the defining adjoint identity. -/
theorem definition_6_17_identity (T : Operator.Map X Y) (hd : Dense (T.domain : Set X))
    (x : T.domain) (y : T.adjoint.domain) :
    Hilbert.innerANNS (T x) y.val = Hilbert.innerANNS x.val (T.adjoint y) :=
  ((LinearPMap.adjoint_isFormalAdjoint hd) y x).symm

/-- I.6.17: the adjoint value is uniquely characterized by this identity. -/
theorem definition_6_17_unique (T : Operator.Map X Y) (hd : Dense (T.domain : Set X))
    (y : T.adjoint.domain) (z : X)
    (hz : ∀ x : T.domain, Hilbert.innerANNS (T x) y.val = Hilbert.innerANNS x.val z) :
    T.adjoint y = z := LinearPMap.adjoint_apply_eq hd y (fun x ↦ (hz x).symm)

/-- The usual bounded adjoint agrees with I.6.17 on the full domain. -/
theorem definition_6_17_bounded [CompleteSpace Y] (T : X →L[ℂ] Y) :
    (T.toPMap ⊤).adjoint = T.adjoint.toPMap ⊤ :=
  T.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp)

/-- I.6.18: closedness of the adjoint does not require closedness of the original operator. -/
theorem theorem_6_18_closed (T : Operator.Map X Y) (hd : Dense (T.domain : Set X)) :
    T.adjoint.IsClosed := LinearPMap.adjoint_isClosed hd

variable [CompleteSpace Y]

/-- I.6.18: density of the adjoint domain. -/
theorem theorem_6_18_dense (T : Operator.Map X Y) (hd : Dense (T.domain : Set X))
    (hc : T.IsClosed) : Dense (T.adjoint.domain : Set Y) := Operator.adjoint_dense T hd hc

/-- I.6.18: equality with the double adjoint, including the domains. -/
theorem theorem_6_18_double (T : Operator.Map X Y) (hd : Dense (T.domain : Set X))
    (hc : T.IsClosed) : T.adjoint.adjoint = T := Operator.adjoint_adjoint T hd hc

/-- Both range/kernel identities in I.6.18; the second retains the closure. -/
theorem theorem_6_18_orthogonals (T : Operator.Map X Y) (hd : Dense (T.domain : Set X))
    (hc : T.IsClosed) :
    T.toFun.rangeᗮ = T.adjoint.ker ∧ T.kerᗮ = T.adjoint.toFun.range.topologicalClosure :=
  ⟨(Operator.ker_adjoint T hd).symm, Operator.orthogonal_ker T hd hc⟩

end ANNS.ChapterI
