module

public import ANNS.ChapterI.CorrectedCylinderHomotopy
public import ANNS.ChapterI.IntervalPrimitiveSupport

/-! # The corrected cylinder homotopy preserves the actual compact support condition

Interior support bounds are obtained from compactness, not assumed. The
correction vanishes below the lower bound and above the upper bound. Thus
the concrete homotopy belongs to the original test-form space on (0,1) times U.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder
open FormHomotopy ExteriorDerivative ParameterPrimitive

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] {p : ℕ}

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem exists_support_bounds (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (η : Tests (ℝ × E) F (p+1) (cylinder U)) :
    ∃ a b : ℝ,0 < a ∧ b < 1 ∧ tsupport θ ⊆ Ioo a b ∧
      Prod.fst '' tsupport η ⊆ Ioo a b := by
  have hK := θ.hasCompactSupport.union (η.hasCompactSupport.image continuous_fst)
  have hs : tsupport θ ∪ Prod.fst '' tsupport η ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    rcases ht with ht | ⟨z,hz,rfl⟩
    · exact θ.tsupport_subset ht
    · exact (η.tsupport_subset hz).1
  obtain ⟨a,b,ha,hb,hK'⟩ := compact_interval_bounds hK hs
  exact ⟨a,b,ha,hb,fun _ hx ↦ hK' (Or.inl hx),fun _ hx ↦ hK' (Or.inr hx)⟩

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem corrected_support_bound (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (η : Tests (ℝ × E) F (p+1) (cylinder U))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hθs : tsupport θ ⊆ Ioo a b)
    (hηs : Prod.fst '' tsupport η ⊆ Ioo a b) :
    tsupport (corrected θ (η : ℝ × E → _)) ⊆ Icc a b ×ˢ (Prod.snd '' tsupport η) := by
  apply closure_minimal _ (isClosed_Icc.prod (η.hasCompactSupport.image continuous_snd).isClosed)
  rintro ⟨t,x⟩ hn
  have hβs : support (fun s ↦ timeContraction (η (s,x))) ⊆ Ioo a b := by
    intro s hs
    apply hηs
    refine ⟨(s,x),subset_tsupport _ ?_,rfl⟩
    intro hz
    apply hs
    change timeContraction (η (s,x))=0
    rw [hz,map_zero]
  have hθs' : support (θ : ℝ → ℝ) ⊆ Ioo a b := (subset_tsupport θ).trans hθs
  constructor
  · by_contra ht
    have hz : correctionCoefficient θ (η : ℝ × E → _) (t,x)=0 := by
      rcases not_and_or.mp ht with hta | htb
      · have ht' : t ≤ a := le_of_lt (lt_of_not_ge hta)
        change (∫ s in (0 : ℝ)..t,timeContraction (η (s,x)))-
          (∫ s in (0 : ℝ)..t,θ s) • cylinderIntegral (η : ℝ × E → _) 0 1 x=0
        rw [integral_zero_below ha.le ht' hβs,integral_zero_below ha.le ht' hθs',zero_smul,sub_zero]
      · have ht' : b ≤ t := le_of_lt (lt_of_not_ge htb)
        change (∫ s in (0 : ℝ)..t,timeContraction (η (s,x)))-
          (∫ s in (0 : ℝ)..t,θ s) • (∫ s in (0 : ℝ)..1,timeContraction (η (s,x)))=0
        rw [integral_eq_unit_above ha.le hb.le ht' hβs,
          integral_eq_unit_above ha.le hb.le ht' hθs',hθ,one_smul,sub_self]
    exact hn (by rw [corrected,hz,map_zero])
  · by_contra hx
    have hz (s : ℝ) : η (s,x)=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hx ⟨(s,x),hs,rfl⟩
    apply hn
    simp [corrected,correctionCoefficient,ParameterPrimitive.primitive,
      cylinderIntegral,parameterIntegral,hz]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem corrected_compact_support (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (η : Tests (ℝ × E) F (p+1) (cylinder U)) :
    HasCompactSupport (corrected θ (η : ℝ × E → _)) ∧
      tsupport (corrected θ (η : ℝ × E → _)) ⊆ cylinder U := by
  obtain ⟨a,b,ha,hb,hθs,hηs⟩ := exists_support_bounds U θ η
  have hs := corrected_support_bound U θ hθ η ha hb hθs hηs
  constructor
  · exact (isCompact_Icc.prod (η.hasCompactSupport.image continuous_snd)).of_isClosed_subset
      (isClosed_tsupport _) hs
  · intro z hz
    obtain ⟨ht,⟨y,hy,hxy⟩⟩ := hs hz
    exact ⟨⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩,hxy ▸ (η.tsupport_subset hy).2⟩

def homotopy (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (η : Tests (ℝ × E) F (p+1) (cylinder U)) :
    Tests (ℝ × E) F p (cylinder U) :=
  ⟨corrected θ η,corrected_smooth θ.contDiff η.contDiff,
    (corrected_compact_support U θ hθ η).1,(corrected_compact_support U θ hθ η).2⟩

theorem test_homotopy_identity (U : Opens E) (θ : TestFunction interval ℝ ⊤)
    (hθ : (∫ s in (0 : ℝ)..1,θ s)=1) (η : Tests (ℝ × E) F (p+1) (cylinder U)) :
    testD (ℝ × E) F p (cylinder U) (homotopy U θ hθ η)+
      homotopy U θ hθ (testD (ℝ × E) F (p+1) (cylinder U) η)=
        η-thom U θ (integrate U η) := by
  apply TestFunction.ext
  intro z
  have hd : (testD (ℝ × E) F (p+1) (cylinder U) η : ℝ × E → _)=extDeriv (η : ℝ × E → _) :=
    funext (testD_apply _ _ _ _ η)
  change testD (ℝ × E) F p (cylinder U) (homotopy U θ hθ η) z+
    corrected θ (testD (ℝ × E) F (p+1) (cylinder U) η : ℝ × E → _) z=_
  rw [testD_apply,hd]
  exact corrected_homotopy U θ η z

end ANNS.CompactCylinder
