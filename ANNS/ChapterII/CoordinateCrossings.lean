module

public import ANNS.ChapterII.LogarithmCrossings

/-! # ANNS Exercise II.2(i,ii). Evaluation on the positive loop in the annulus -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval

namespace ANNS.ChapterII

namespace AnnularExponential

def around (f : C(domain, ℂˣ)) : C(I, ℂˣ) :=
  ⟨f ∘ traverse,f.continuous.comp traverse_continuous⟩

theorem around_closed (f : C(domain, ℂˣ)) : around f 1 = around f 0 :=
  congrArg f traverse_closed

def coordinateUnit : C(domain, ℂˣ) where
  toFun z := Units.mk0 z.val (nonzero z)
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_subtypeVal,continuous_subtypeVal.inv₀ nonzero⟩

theorem coordinate_phase :
    basedPhase (around coordinateUnit) (around_closed coordinateUnit) = generator := by
  have h (t : I) : phase (around coordinateUnit t) = generator t := by
    apply Circle.ext
    change (generator t : ℂ) / (‖(generator t : ℂ)‖ : ℂ) = _
    rw [Circle.norm_coe,Complex.ofReal_one,div_one]
  ext t : 2
  change phase (around coordinateUnit t) / phase (around coordinateUnit 0) = generator t
  rw [h,h,generator.source,div_one]

theorem coordinate_crossings (N : ℕ) (t : ℕ → I) (g : ℕ → I → ℂ)
    (h0 : t 0 = 0) (h1 : t (N+1) = 1)
    (ht : ∀ i ≤ N, t i ≤ t (i+1))
    (hc : ∀ i ≤ N, ContinuousOn (g i) (Set.Icc (t i) (t (i+1))))
    (he : ∀ i ≤ N, ∀ x ∈ Set.Icc (t i) (t (i+1)), Exp (g i x) = coordinateUnit (traverse x)) :
    crossings N t g = -1 := by
  rw [exercise_II_2_i_crossings _ (around_closed coordinateUnit) N t g h0 h1 ht hc he,
    coordinate_phase,generator_winding,Int.cast_one]

end AnnularExponential

end ANNS.ChapterII
