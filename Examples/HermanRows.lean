import ANNSUedaBridge.HermanRowsUniform
open Set Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {H M N ε r θ : ℝ} {F G : ℂ → ℂ} {V : CircleDeg1Liftˣ}

example (d : DiskJet H M F) : DiskJet (H-1) M (deriv F) := d.derivative

example (p : Slopes N) (s : 10 ≤ H) (d : DiskJet H M F) :
    Source 1 (rowMass N M) (barSeries H F) ∧
      Source 1 (rowMass N M) (dzSeries H F) := p.sources s d

example (q : Quiet V F θ ε (r+100)) (p : Slopes N)
    (b : choiceBound N ε) (s : 1 ≤ r) : ∃ B, PeriodChart V F B r :=
  (q.stitch p b s).exists_chart s

example : ∃ ε : ℝ, 0 < ε ∧ CanInduce ε := some_induction

example : ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ (g : Circle ≃ₜ Circle)
      (V : CircleDeg1Liftˣ), (V:CircleDeg1Lift).translationNumber = Int.fract θ →
      (∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((V:CircleDeg1Lift) x)) →
      (AnalyticRotation g θ ↔ AtWidth θ V R) := remark_3_11_threshold

example : ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ →
    ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (r : ℝ), R ≤ r →
      Wide V F θ r → RotationConjugate V θ := remark_3_11_uniform
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.InnerJet
#print axioms ANNS.ChapterIII.Dynamics.Herman.outside
#print axioms ANNS.ChapterIII.Dynamics.Herman.outside.deriv_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.InnerJet.window
#print axioms ANNS.ChapterIII.Dynamics.Herman.dprod
#print axioms ANNS.ChapterIII.Dynamics.Herman.InnerJet.nonneg
#print axioms ANNS.ChapterIII.Dynamics.Herman.InnerJet.multiply
#print axioms ANNS.ChapterIII.Dynamics.Herman.inner_product
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.smaller
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.derivative
#print axioms ANNS.ChapterIII.Dynamics.Herman.sliceAt
#print axioms ANNS.ChapterIII.Dynamics.Herman.disc_row
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.on_slice
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.slice
#print axioms ANNS.ChapterIII.Dynamics.Herman.attenuate
#print axioms ANNS.ChapterIII.Dynamics.Herman.cropHeight
#print axioms ANNS.ChapterIII.Dynamics.Herman.attenuate_cont
#print axioms ANNS.ChapterIII.Dynamics.Herman.attenuate_exact
#print axioms ANNS.ChapterIII.Dynamics.Herman.attenuate_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.crop_cont
#print axioms ANNS.ChapterIII.Dynamics.Herman.crop_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.crop_exact
#print axioms ANNS.ChapterIII.Dynamics.Herman.InnerJet.weight
#print axioms ANNS.ChapterIII.Dynamics.Herman.rowCut
#print axioms ANNS.ChapterIII.Dynamics.Herman.row_window
#print axioms ANNS.ChapterIII.Dynamics.Herman.row_cont
#print axioms ANNS.ChapterIII.Dynamics.Herman.row_patch
#print axioms ANNS.ChapterIII.Dynamics.Herman.rowSeries
#print axioms ANNS.ChapterIII.Dynamics.Herman.row_left
#print axioms ANNS.ChapterIII.Dynamics.Herman.row_right
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes
#print axioms ANNS.ChapterIII.Dynamics.Herman.some_slopes
#print axioms ANNS.ChapterIII.Dynamics.Herman.barSeries
#print axioms ANNS.ChapterIII.Dynamics.Herman.dzSeries
#print axioms ANNS.ChapterIII.Dynamics.Herman.rowMass
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.sources
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.ratio
#print axioms ANNS.ChapterIII.Dynamics.Herman.frame_ball
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.mirror
#print axioms ANNS.ChapterIII.Dynamics.Herman.clipped
#print axioms ANNS.ChapterIII.Dynamics.Herman.joinPeriod
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.clipped_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.join_mirror
#print axioms ANNS.ChapterIII.Dynamics.Herman.DiskJet.join_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.join_seam
#print axioms ANNS.ChapterIII.Dynamics.Herman.join_local
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.local_ratio
#print axioms ANNS.ChapterIII.Dynamics.Herman.price
#print axioms ANNS.ChapterIII.Dynamics.Herman.choiceBound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.tolerance
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost_identity
#print axioms ANNS.ChapterIII.Dynamics.Herman.choiceBound.pay
#print axioms ANNS.ChapterIII.Dynamics.Herman.choiceBound.size
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.coefficient
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stitch
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.charts
#print axioms ANNS.ChapterIII.Dynamics.Herman.some_charts
#print axioms ANNS.ChapterIII.Dynamics.Herman.some_induction
#print axioms ANNS.ChapterIII.Dynamics.Herman.uniform_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.common_threshold
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_threshold
#print axioms ANNS.ChapterIII.Dynamics.Herman.change_number
#print axioms ANNS.ChapterIII.Dynamics.Herman.normalize_lift
#print axioms ANNS.ChapterIII.Dynamics.Herman.undo_normalization
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_uniform
