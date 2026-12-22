import ANNSUedaBridge.CircleBrjunoLinear
open Set Filter Metric Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open scoped Topology
noncomputable section
section
variable {θ k q r d M : ℝ} {F : ℂ → ℂ} {z : ℂ}
example (h : Irrational θ) (b : IsBrjuno θ) :
    Summable (debit θ) ∧ Tendsto (reserve θ) atTop (𝓝 0) := reserve_vanish h b
example (h : Irrational θ) (n : ℕ) :
    Stage θ (level n) (cutoff θ n) (debit θ n) := stage h n
example (h : Signal F r M) (hd : 0 < d) (hz : z ∈ band (r-d)) :
    HasSum (fun l : ℤ => modeAt F l z) (F z) := h.reconstruct hd hz
example (s : Stage θ k q d) (h : Signal F r M) (hz : z ∈ band (r-d)) :
    ‖F z - truncate F q z‖ ≤ M * Real.exp (-61*k) := s.tail h hz
example (s : Stage θ k q d) (h : Signal F r M) (hz : z ∈ band (r-d)) :
    ‖correction F θ q z‖ ≤ M * Real.exp (4*k) := s.amplitude h hz
example (s : Stage θ k q d) (h : Signal F r M) (hr : d < r) (ha : OnAxis F) :
    ∃ U, Signal U (r-d) (M * Real.exp (4*k)) ∧ OnAxis U ∧
      ∀ z ∈ band (r-d), ‖F z - (U (z+θ) - U z) - coeff F 0‖ ≤ M * Real.exp (-61*k) :=
  s.approximate h hr ha
end
end
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.level
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.level_one
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.level_pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.level_succ
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.threshold
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slot
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.above
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.cutoff
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.cutoff_one
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.cutoff_pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.cutoff_upper
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.level_sum
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.sums_to_last
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.at_slot
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.sum_div
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.debit
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.debit_pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.debit_prod
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.debit_summable
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reserve
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reserve_nonneg
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reserve_vanish
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reserve_step
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reserve_mono
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.debit_le_reserve
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.stage
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.min_debit
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.max_price
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.decay
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.decay_pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.decay_sum
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.decay_summable
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.decay_bound
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.band
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.band_mono
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.real_mem
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.shifted
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.succ
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.flip_mem
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.buffer
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.nonneg
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_hol
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_real
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_add
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_period
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_norm
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_real_norm
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_zero
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_inverse
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wv_flip
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.gap_wv
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.coeff
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.modeAt
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.line_mem
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.slide
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.line
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.axis
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.real_line
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.height
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exp_split
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.vertical_decay
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.reduced
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.high
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.reconstruct
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.block
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.mem_block
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.block_neg
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.block_zero
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.gap_lower
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.truncate
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.tail
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.response
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.correction
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.individual
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.amplitude
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.correction_hol
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.correction_period
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OnAxis
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OnAxis.coefficients
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OnAxis.correct
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.solve_one
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.solve
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.approximate
