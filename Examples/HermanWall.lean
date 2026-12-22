import ANNSUedaBridge.HermanWallDerivative
open Set
open scoped ComplexConjugate
open ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {A d : ℝ} {F J : ℂ → ℂ}

example :
    ∃ M : ℝ, 0 < M ∧ M ≤ 1/1000000 ∧
      ∀ A d F, 1 ≤ A → 5 ≤ d → EdgeJet d 4 M F → WallReal d F →
        ∃ J, Welded A d F J := universal_welding

example (u : Welded A d F J) (z : ℂ) (i : |z.re| < 1/16) (a : |z.im| < d-1) :
    J (z+A) = J z + A + F (J z) := u.seam z i a

example (u : Welded A d F J) (z : ℂ) (i : |z.re| < 1/16) (a : d+2 < |z.im|) :
    J (z+A) = J z + A := u.high z i a

example (u : Welded A d F J) (z : ℂ) (h : z ∈ wallInterior A d) :
    ‖deriv J z-1‖ ≤ 1/1000 := u.deriv_bound h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeWeight.left
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeWeight.right
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_left
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_right
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.wall_ratio
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.wall_outside
#print axioms ANNS.ChapterIII.Dynamics.Herman.WallReal
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallClip
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallJoin
#print axioms ANNS.ChapterIII.Dynamics.Herman.WallReal.join_mirror
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet.clip_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.EdgeJet.wall_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_left_id
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_outer_id
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_inner_add
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_local_id
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_local_blend
#print axioms ANNS.ChapterIII.Dynamics.Herman.compress_unit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.off_ratio
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallRegion
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallRegion_conj
#print axioms ANNS.ChapterIII.Dynamics.Herman.Slopes.wall_region
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_straighten
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldZone
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldZone_open
#print axioms ANNS.ChapterIII.Dynamics.Herman.wall_margin
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealCorrection.inside_wall
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldedChart
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldedChart_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldedChart_left
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldedChart_center
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldedChart_high
#print axioms ANNS.ChapterIII.Dynamics.Herman.weldedChart_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.universal_welding
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.real
#print axioms ANNS.ChapterIII.Dynamics.Herman.wallInterior
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.buffer
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.deriv_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.axis_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.axis_pos
