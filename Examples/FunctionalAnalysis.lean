import ANNS

-- Use the metric/filter-base completeness bridge on the familiar complex line.
example : ANNS.TVS.BasisComplete ℂ :=
  (ANNS.ChapterI.mini_6_3 (V := ℂ) (fun x y a ↦ dist_add_right x y a)).mpr inferInstance

-- No extra analytic input is needed for the Appendix's nonclosed hyperplane.
example : ∃ A : Submodule ℂ ANNS.TVS.SequenceSpace,
    Module.finrank ℂ (ANNS.TVS.SequenceSpace ⧸ A) = 1 ∧
      ¬ IsClosed (A : Set ANNS.TVS.SequenceSpace) := ANNS.ChapterI.mini_6_6_v

-- Closedness, not finite dimension, is the exact quotient separation criterion.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] (A : Submodule ℂ V) (hA : IsClosed (A : Set V)) :
    T2Space (V ⧸ A) := (ANNS.ChapterI.lemma_6_2_iii A).mpr hA

-- The exercise produces the actual addition homeomorphism, not just a vector-space complement.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    (A : Submodule ℂ V) [FiniteDimensional ℂ A]
    (hsurj : Function.Surjective (fun g : V →L[ℂ] ℂ ↦ g.comp A.subtypeL)) :
    ∃ B : Submodule ℂ V, IsClosed (B : Set V) ∧
      ∃ e : (A × B) ≃L[ℂ] V, ∀ x, e x = (x.1 : V) + x.2 :=
  ANNS.ChapterI.mini_6_8_equiv A hsurj

-- Cite the closed range theorem with both actual range identities.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (hT : IsClosed (Set.range T)) :
    (ANNS.Dual.transpose T).range = ANNS.Dual.annihilator T.ker :=
  (ANNS.ChapterI.theorem_6_11_annihilators T hT).2

-- The weak-star statement is about a different topology on the same dual vectors.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (hT : IsClosed (Set.range (ANNS.Dual.weakTranspose T))) :
    IsClosed (Set.range T) := (ANNS.ChapterI.theorem_6_11_i_iff_ii T).mpr hT

-- Schauder's reverse implication needs no reflexivity assumption.
example {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (T : X →L[ℂ] Y) (hT : IsCompactOperator (ANNS.Dual.transpose T)) :
    IsCompactOperator T := (ANNS.ChapterI.theorem_6_12 T).mpr hT

-- The example really lives in a complete complex Hilbert space.
noncomputable example : InnerProductSpace ℂ ANNS.TVS.SequenceSpace := inferInstance
example : CompleteSpace ANNS.TVS.SequenceSpace := inferInstance

-- The closed, densely defined diagonal operator cannot have a full continuous extension.
example : ANNS.Operator.diagonal.IsClosable := ANNS.Operator.diagonal_closed.isClosable
example : ¬ ∃ F : ANNS.TVS.SequenceSpace →L[ℂ] ANNS.TVS.SequenceSpace,
    ∀ x : ANNS.Operator.diagonal.domain, F x.val = ANNS.Operator.diagonal x :=
  ANNS.Operator.diagonal_no_continuous_extension

-- Double-adjoint equality applies to the actual closed unbounded diagonal operator.
example : ANNS.Operator.diagonal.adjoint.adjoint = ANNS.Operator.diagonal :=
  ANNS.ChapterI.theorem_6_18_double _ ANNS.Operator.diagonal_dense ANNS.Operator.diagonal_closed

-- Standard Borel examples enter through the weaker, modulo-null hypothesis of ANNS.
example : TopologicalSpace.SeparableSpace (MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :=
  ANNS.ChapterI.lemma_6_21 _ (ANNS.Measure.moduloNull_of_countablyGenerated _)

-- The three orthogonal summands provide unique actual components of each vector.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B K : Submodule ℂ H} (h : ANNS.Hilbert.OrthogonalDecomposition3 A B K) (y : H) :
    ∃! t : A × B × K, (t.1 : H) + (t.2.1 : H) + (t.2.2 : H) = y :=
  h.exists_unique_components y

-- At p = 1/2 the explicit metric, rather than the ordinary Lp quasi-distance, is essential.
open scoped ENNReal in
example :
    let _ : MetricSpace (MeasureTheory.Lp ℂ (1 / 2) ANNS.Lp.unitMeasure) :=
      ANNS.Lp.metric (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
    ∀ φ : MeasureTheory.Lp ℂ (1 / 2) ANNS.Lp.unitMeasure →L[ℂ] ℂ, φ = 0 :=
  ANNS.ChapterI.mini_6_27_iv (by norm_num) (by norm_num)

-- Mackey's theorem also applies when the original locally convex space is not complete.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [PolynormableSpace ℂ V] (A : Set V)
    (hA : ANNS.TVS.Bounded ((toWeakSpace ℂ V) '' A)) : ANNS.TVS.Bounded A :=
  (ANNS.ChapterI.remark_6_35 A).mpr hA

-- Pointwise bounds in the dual bound a set in any normed space, without completeness.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : Set V}
    (hA : ∀ f : StrongDual ℂ V, ∃ C, ∀ x ∈ A, ‖f x‖ ≤ C) : ANNS.TVS.Bounded A := by
  apply (ANNS.TVS.bounded_iff_seminorm_bddAbove (norm_withSeminorms ℂ V) A).mpr
  intro _
  exact ANNS.TVS.seminorm_bounded_of_dual_bounded hA (normSeminorm ℂ V) continuous_norm

-- The strong topology is the actual ANNS topology, and the inverse is operator-norm continuous.
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    Continuous (ANNS.ChapterI.mini_6_38 (V := V)).symm :=
  (ANNS.ChapterI.mini_6_38 (V := V)).symm.continuous

example (f : StrongDual ℂ ℂ) :
    ANNS.DualPair.strongSeminorm (topDualPairing ℂ ℂ) ANNS.DualPair.unitBallSet f = ‖f‖ :=
  ANNS.DualPair.strongSeminorm_unitBall f

-- The adjoint is continuous for strong topologies even on general locally convex spaces.
example {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [PolynormableSpace ℂ V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [PolynormableSpace ℂ W] (f : V →L[ℂ] W) : Continuous (ANNS.ChapterI.mini_6_39_ii f) :=
  (ANNS.ChapterI.mini_6_39_ii f).continuous

-- Restriction between genuine open intervals is continuous for every derivative seminorm.
noncomputable section

example
    (K : ANNS.SmoothFunctions.CompactCover (Set.Ioo (-2 : ℝ) 2))
    (L : ANNS.SmoothFunctions.CompactCover (Set.Ioo (-1 : ℝ) 1))
    (hK : K.CoversLocally) (hm : Monotone K.sets) :
    ANNS.SmoothFunctions.Space isOpen_Ioo K →L[ℂ]
      ANNS.SmoothFunctions.Space isOpen_Ioo L :=
  ANNS.SmoothFunctions.restriction (U := Set.Ioo (-2 : ℝ) 2) (V := Set.Ioo (-1 : ℝ) 1) isOpen_Ioo
    (fun x hx ↦ ⟨by linarith [hx.1],by linarith [hx.2]⟩) isOpen_Ioo K L hK hm
