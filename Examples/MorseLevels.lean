import ANNS.ChapterI.TorusCellPartition

noncomputable section

open ANNS Set Topology

example : IsQuotientMap CircleHeight.attach := CircleHeight.attach_quotient

open TorusHeight

example (x : Space) (hx : x ∈ torus) :
    Stationary x ↔ x = (3,0,0) ∨ x = (1,0,0) ∨ x = (-3,0,0) ∨ x = (-1,0,0) :=
  critical_points hx

example : closedLevel (-2) ≃ₜ planar (-2 + 3) := capDisk _ (by norm_num)
example : closedLevel 0 ≃ₜ Circle × Icc (-1:ℝ) 1 := annulus _ (by norm_num) (by norm_num)
example : closedLevel 2 = torus \ missingDisk 2 := punctured_level 2
example : IsQuotientMap square := square_quotient
