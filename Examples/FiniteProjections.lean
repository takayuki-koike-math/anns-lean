import ANNS.ChapterIII.FiniteProjections

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open TopologicalSpace Filter Set
open scoped Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Atlas.Ramification in
example : Branched Square.smooth.atlas Atlas.line Square.projection {0} 2 :=
  Square.example_2_42.2.1

open Parametrization

-- Choose the projection and the number of sheets before specifying the size.
example {n m : ℕ} {D : Opens (H n)} {p : D} {S : Set D}
    (h0 : p.val = 0)
    (hi : Branches.Irreducible (model D) p (setGerm (model D) p S))
    (hd : Dimension.ofGerm (model D) p (setGerm (model D) p S) = m) :
    ∃ (L : Change n m) (d : H m → ℂ) (q : ℕ), 1 ≤ q ∧
      ∀ W ∈ 𝓝 p, ∀ δ : ℝ, 0 < δ →
        ∃ r s, 0 < r ∧ r < δ ∧ 0 < s ∧ s < δ ∧ box L r s ⊆ Subtype.val '' W ∧
          Parametrized (project L) (Euclidean.ambient S ∩ box L r s) (disc m r) d q :=
  Euclidean.boxes h0 hi hd

-- The good set is connected, dense in the cut-out set and embedded in the ambient space.
example {n m q : ℕ} {f : H n → H m} {A : Set (H n)} {U : Set (H m)} {d : H m → ℂ}
    (P : Parametrized f A U d q) :
    IsConnected (overSet f A (away U d)) ∧ A ⊆ closure (overSet f A (away U d)) ∧
      ∃ C : Atlas (overSet f A (away U d)), IsComplexManifold C.object ∧
        PureDim C.object m ∧ C.Embedding (Atlas.plain n) Subtype.val :=
  ⟨P.connected, P.dense, by
    obtain ⟨C,hC,hm,he,_⟩ := P.unramified
    exact ⟨C,hC,hm,he⟩⟩

-- Even exceptional fibres obey the same upper bound.
example {n m q : ℕ} {f : H n → H m} {A : Set (H n)} {U : Set (H m)} {d : H m → ℂ}
    (P : Parametrized f A U d q) (p : P.base) :
    (P.toBase ⁻¹' {p}).ncard ≤ q :=
  (P.finite_map.2.2 p).2

-- The one-dimensional base can be punctured just at zero.
example {f : H 2 → ℂ} (hf : AnalyticAt ℂ f 0) (he : f 0 = 0)
    (hi : Irreducible (Oka.HolGerm.ofFun f hf)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (L : Change 2 1) (d : H 1 → ℂ) (q : ℕ) (r s : ℝ), 1 ≤ q ∧
      0 < r ∧ r < δ ∧ 0 < s ∧ s < δ ∧ away (disc 1 r) d = disc 1 r \ {0} ∧
      Parametrized (project L) (Plane.locus f ∩ box L r s) (disc 1 r) d q := by
  obtain ⟨L,d,q,hq,H⟩ := Plane.plane_curve hf he hi
  obtain ⟨r,s,hr,hr',hs,hs',_,hd,h⟩ := H _ univ_mem δ hδ
  exact ⟨L,d,q,r,s,hq,hr,hr',hs,hs',hd,h⟩
