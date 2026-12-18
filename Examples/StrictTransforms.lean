import ANNS.ChapterIII.StrictTransforms

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Modification

variable {R T : LocRingSpC} {φ : T ⟶ R} {A : Set R.space}
    (h : IsComplexManifold R) (g : IsComplexManifold T)
    (f : Over φ A) (s : Small R A) (L : Weil.Divisor R)

example (P : Weil.Component R) : (strictDivisor h g f L).val (liftPrime h g f s P) = L.val P :=
  strict_at h g f s L P

example : Weil.support (transform h g (f.full g) L - strictDivisor h g f L) ⊆ φ.val.base ⁻¹' A :=
  exceptional_support h g f L

example (G : pushDomain h g f s) : pushforward h g f s G = L ↔
    Weil.support (G.val - strictDivisor h g f L) ⊆ φ.val.base ⁻¹' A :=
  decomposition h g f s G L

example : pushforward h g f s ⟨_,total_mem h g f s L⟩ = L := push_total h g f s L
