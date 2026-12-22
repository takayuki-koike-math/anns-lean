import ANNSUedaBridge.HermanMirrorSeam
open Set Function
open scoped ComplexConjugate
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {A M r : ℝ} {F G J U : ℂ → ℂ} {z : ℂ}

example (p : 0 < A) (d : Source A M F) (e : Source A M G) (m : M ≤ 1/16) :
    ∃ P, RealCorrection A M F G P := real_correction p d e m

example (s : 0 < r) (d : Source 1 M F) :
    Source r⁻¹ M (compressed r F) := compressed_source s d

example (h : ∀ z, J (conj z) = conj (J z)) (p : LocalRatio r F G J z)
    (t : LocalRatio r F G J (conj z)) : CanStraighten r F G J z :=
  local_reflect h p t

example (s : 0 < r) (d : Source 1 M F) (e : Source 1 M G) (m : M ≤ 1/16) :
    ∃ K, UnitCorrection r M F G K := unit_correction s d e m

example {T : CircleDeg1Liftˣ} (u : Stitch T U J F G r M) (s : 1 ≤ r) :
    ∃ B, PeriodChart T U B r := u.exists_chart s
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.imageConj
#print axioms ANNS.ChapterIII.Dynamics.Herman.balance
#print axioms ANNS.ChapterIII.Dynamics.Herman.balance_real
#print axioms ANNS.ChapterIII.Dynamics.Herman.balance_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.balance_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.imageConj_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.balance_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.balance_lip
#print axioms ANNS.ChapterIII.Dynamics.Herman.chart_of_contraction
#print axioms ANNS.ChapterIII.Dynamics.Herman.balanced_chart
#print axioms ANNS.ChapterIII.Dynamics.Herman.chart_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.MirrorRatio
#print axioms ANNS.ChapterIII.Dynamics.Herman.ratio_solution
#print axioms ANNS.ChapterIII.Dynamics.Herman.MirrorRatio.solution
#print axioms ANNS.ChapterIII.Dynamics.Herman.balance_nonzero
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection
#print axioms ANNS.ChapterIII.Dynamics.Herman.real_correction
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.back
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.back_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.back_mirror
#print axioms ANNS.ChapterIII.Dynamics.Herman.restore
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.restore_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.restore_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.restore_mirror
#print axioms ANNS.ChapterIII.Dynamics.Herman.dilate_jac
#print axioms ANNS.ChapterIII.Dynamics.Herman.MirrorRatio.mul
#print axioms ANNS.ChapterIII.Dynamics.Herman.compress
#print axioms ANNS.ChapterIII.Dynamics.Herman.compress_conj
#print axioms ANNS.ChapterIII.Dynamics.Herman.compressed
#print axioms ANNS.ChapterIII.Dynamics.Herman.compressed_mode
#print axioms ANNS.ChapterIII.Dynamics.Herman.compressed_source
#print axioms ANNS.ChapterIII.Dynamics.Herman.MirrorRatio.compress
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.restore_pullback
#print axioms ANNS.ChapterIII.Dynamics.Herman.CanStraighten
#print axioms ANNS.ChapterIII.Dynamics.Herman.UnitCorrection
#print axioms ANNS.ChapterIII.Dynamics.Herman.unit_correction
#print axioms ANNS.ChapterIII.Dynamics.Herman.UnitCorrection.real
#print axioms ANNS.ChapterIII.Dynamics.Herman.jac_unique
#print axioms ANNS.ChapterIII.Dynamics.Herman.LocalRatio
#print axioms ANNS.ChapterIII.Dynamics.Herman.local_reflect
#print axioms ANNS.ChapterIII.Dynamics.Herman.frame
#print axioms ANNS.ChapterIII.Dynamics.Herman.core
#print axioms ANNS.ChapterIII.Dynamics.Herman.core_open
#print axioms ANNS.ChapterIII.Dynamics.Herman.frame_conj
#print axioms ANNS.ChapterIII.Dynamics.Herman.Stitch
#print axioms ANNS.ChapterIII.Dynamics.Herman.Stitch.maps
#print axioms ANNS.ChapterIII.Dynamics.Herman.Stitch.hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Stitch.period
#print axioms ANNS.ChapterIII.Dynamics.Herman.Stitch.exists_chart
