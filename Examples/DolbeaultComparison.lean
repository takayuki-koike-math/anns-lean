import ANNS.ChapterIII.DolbeaultComparison

noncomputable section

open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation
open Dolbeault FormTopology
variable {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    {n r p q : ℕ} {A : Atlas X} (b : A.Pure n) (E : Object A r)

example : Dol E.data p 0 ≃ₗ[ℂ] (omega b E p).HolSections ⊤ :=
  omegaZero b p E

example : Dolc E.data b p 0 ≃ₗ[ℂ] sectionsC (omega b E p) :=
  omegaZeroC b p E

example : Dol E.data p q ≃ₗ[ℂ] sheafH (omega b E p) q :=
  dolbeaultIso b E p q

example : DolKc E.data b p q ≃ₗ[ℂ] sheafHc (omega b E p) q :=
  currentIsoC b E p q

example (v : Dolc E.data b p q) :
    currentIsoC b E p q (inclusionC E.data b p q v) = dolbeaultIsoC b E p q v :=
  (theorem_2_116 b E p q).2.2 v

variable (C D : Cover E.data) (K L : CompactExhaustion X)

example : C.topoC p q K b = D.topoC p q L b := C.topoC_eq p q K b D L

example : T2Space (C.topDol p (q+1)) ↔
    IsClosed ((C.differential p q).range : Set (C.Global p (q+1))) :=
  C.hausdorff_succ p q

example [FiniteDimensional ℂ (C.topDol p q)] : T2Space (C.topDol p q) :=
  C.finite_hausdorff p q

example : C.LF p q K ≃L[ℂ] D.LF p q L := C.changeLF p q K D L
