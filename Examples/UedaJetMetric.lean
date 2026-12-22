import ANNSUedaBridge.JetClassesMetric

open Set Ueda Ueda.Geometry ANNS.ChapterIV.SmoothCurve ANNS.ChapterV.DiscWeights
open scoped Manifold ContDiff

-- The semipositive metric here is on the divisor line bundle near the curve.
example {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C Ω : Set X} {J : Type} {A : System C J Ω}
    (hs : Smooth C) (hc : IsCompact C) (hk : IsConnected C) (ha : A.Order 1)
    (hw : (Curve.divisor hs hc A).HasSmooth) (hf : Line.FPLB C) :
    InfiniteType C ∧
      (A.ueda (ANNS.ChapterIV.SmoothCurve.empty hs hc)).TrivialNear C := by
  obtain ⟨hi,_,_,ht⟩ := Curve.theorem_3_4 hs hc hk ha hw
  exact ⟨hi,ht hf⟩
