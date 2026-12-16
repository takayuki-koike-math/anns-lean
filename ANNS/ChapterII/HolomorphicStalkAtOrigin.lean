module

public import ANNS.ChapterI.GermConvergent

/-! # ANNS II.3.55. A stalk on the original domain and convergent power series -/

@[expose] public section
noncomputable section

open ANNS.HolomorphicGerm

namespace ANNS.ChapterII

variable {Ω : Set ℂ} (ho : IsOpen Ω) (h : (0 : ℂ) ∈ Ω)

/-- Open-domain representatives modulo equality on a smaller open neighborhood.
This is the stalk and the ring of convergent series from Mini-Exercise I.9.2(i). -/
def example_3_55 : Stalk (ho.mem_nhds h) ≃+* convergent :=
  mini_exercise_9_2_i (ho.mem_nhds h)

theorem example_3_55_coordinate :
    (example_3_55 ho h).symm variableSeries =
      mk (ho.mem_nhds h) (coordinateSection ho h) :=
  variable_to_coordinate _ ho h

end ANNS.ChapterII
