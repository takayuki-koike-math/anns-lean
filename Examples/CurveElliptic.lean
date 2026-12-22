import ANNS.ChapterIII.CurveElliptic

/-! Genus and the complex atlas on an arbitrary universal cover. -/

open ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.CurveIndex TranslationCurve

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [ConnectedSpace X] {A : Atlas X} (b : A.Pure 1)
    {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {p : Y → X} (hp : IsCoveringMap p)

include b in
example (x : X) (h : genus A = 1) :
    ∃ (q : ℂ → X) (hq : IsCoveringMap q),
      q 0 = x ∧ Atlas.Lift.LocalBiholo A hq.isLocalHomeomorph Atlas.line :=
  plane_of_genus_one b x h

include b in
example (h : genus A = 1) :
    Nonempty ((Atlas.Lift.atlas A hp.isLocalHomeomorph).Biholo Atlas.line) :=
  (lemma_2_178_one b hp).mp h

include b in
example (h : IsElliptic A) : genus A = 1 := (genus_one_iff_elliptic b).mpr h

include b in
example (h : Nonempty ((Atlas.Lift.atlas A hp.isLocalHomeomorph).Biholo Tangent.diskAtlas)) :
    1 < genus A := genus_gt_one_of_disk b hp h

include b in
example (open_cases : OpenUniformization (Atlas.Lift.atlas A hp.isLocalHomeomorph))
    (h : 1 < genus A) :
    Nonempty ((Atlas.Lift.atlas A hp.isLocalHomeomorph).Biholo Tangent.diskAtlas) :=
  (lemma_2_178_disk b hp open_cases).mp h
