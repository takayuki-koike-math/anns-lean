import ANNSUeda.Theorem813

open ANNS.ChapterIV.SmoothCurve
open scoped Topology Manifold ContDiff
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}
  (hs : Smooth C) (hc : IsCompact C) (hk : IsConnected C)
  {J : Type} {Ω : Set X} {A : System C J Ω}

include hs hc hk in
example (ha : A.Order 1) (hi : InfiniteType C)
    (x : C) (hf : Finite (A.monodromy x).range) : A.Foliates :=
  (theorem_8_13_i hs hc hk ha ((System.infinite_iff hs hc ha).mpr hi) x hf).1.2

include hs hc hk in
example (ha : A.Order 1) (hi : A.Infinite) (ht : Torsion hs hc) :
    A.Linearizes := (theorem_8_13 hs hc hk ha hi (torsion_criterion hs hc hk ha ht)).1

include hs hc hk in
example (ha : A.Order 1) (hi : A.Infinite)
    (d : Ueda.Ordinary.EuclideanPicardMetric (Pic C))
    (hd : Arithmetic hs hc (ha.unitary hs hc) d) : A.Linearizes :=
  (theorem_8_13_ii hs hc hk ha hi d hd).1

include hs hc hk in
example (ha : A.Order 1) (ht : Torsion hs hc)
    (hn : ¬ Ueda.Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :
    ∃ m,FiniteType C m :=
  finite_type_of_no_flat_system hs hc hk ⟨J,Ω,A,ha⟩ ht hn

end
