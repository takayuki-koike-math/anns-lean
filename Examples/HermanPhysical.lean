import ANNSUedaBridge.HermanPhysicalOrbit
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {A d r : ℝ} {F J : ℂ → ℂ} {z : ℂ}

example (a : PeriodData A d r F J) :
    OrbitChart A F (quotientLift A d F J) (physicalAngle A d J) := a.orbit_chart

example (a : PeriodData A d r F J) (i : withinUnit z) (h : z ∈ band 2)
    (u : F z ∈ band 2) (j : (F z).re < 1) :
    physicalAngle A d J (F z) = physicalAngle A d J z + 1 := a.physical_seam i h u j

example (a : PeriodData A d r F J) (i : withinUnit z) (h : z ∈ band 2)
    (u : F z ∈ band 2) (j : 1 ≤ (F z).re) :
    quotientLift A d F J (physicalAngle A d J (F z-1)) = physicalAngle A d J z+1 :=
  a.physical_turn i h u j

example (a : PeriodData A d r F J) (i : withinUnit z) (h : z ∈ band 2) :
    physicalAngle A d J z ∈ band (shrink A * 2) :=
  a.orbit_chart.beginAt le_rfl i h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.physicalAngle
#print axioms ANNS.ChapterIII.Dynamics.Herman.centralWindow
#print axioms ANNS.ChapterIII.Dynamics.Herman.window_convex
#print axioms ANNS.ChapterIII.Dynamics.Herman.window_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.window_interior
#print axioms ANNS.ChapterIII.Dynamics.Herman.small_window
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.window_back
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.window_error
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.window_horizontal
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.window_inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.window_tangent
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.window_lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angular_shrink
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.physical_height
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.physical_flat
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.unit_interval
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.physical_drift
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.physical_re
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.end_interval
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.window_undo
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.physical_seam
#print axioms ANNS.ChapterIII.Dynamics.Herman.unit_sub_band
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.physical_crossing
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.physical_turn
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.orbit_chart
