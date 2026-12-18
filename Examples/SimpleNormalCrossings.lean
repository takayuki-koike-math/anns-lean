import ANNS.ChapterIII.SimpleNormalCrossings

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Crossings

example : Simple Node.A.object (Node.axis 0 ∪ Node.axis 1) := axes_snc

example : HasSNC (weights 2 3) := snc 2 3

example : HasSNC (0 : Weil.Divisor Node.A.object) := zero Node.A.manifold

example : Normal (ProjectiveAtlas.standard 2).object NodalCubic.curve ∧
    ¬ Simple (ProjectiveAtlas.standard 2).object NodalCubic.curve := Cubic.distinction
