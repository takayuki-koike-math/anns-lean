import ANNS.ChapterIII.BallDolbeaultVanishing

open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation Dolbeault Domains

variable {n p q r : ℕ} {R : ℝ}

example (hR : 0 < R) (hp : p ≤ n) (hq : 1 ≤ q) :
    Subsingleton (scalar (Atlas.domain (Domains.ball n R)) p q) :=
  example_2_117 hR hp hq

example (E : Object (Atlas.domain (Domains.ball n R)) r)
    (g : E.data.Form ⊤ p (q+1)) (hg : E.data.dbar ⊤ p (q+1) g = 0) :
    ∃ f : E.data.Form ⊤ p q, E.data.dbar ⊤ p q f = g :=
  ball_solve E g hg
