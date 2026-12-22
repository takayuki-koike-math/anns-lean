import ANNS.ChapterIII.FlatFiberVanishing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
open CategoryTheory TopologicalSpace ANNS.ChapterIII
open ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Laurent
open ANNS.ChapterIII.FiberExpansion.Line
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry.AnalyticGeometry ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
variable [T2Space X] [SecondCountableTopology X] (h : P.IsUnitaryFlat)
variable (p : Line.Represents P a) (r : Radial A) (q : Radial D)
variable {F G : P.I → P.I → X → ℂ → ℂ}
variable (f : Overlap.Cocycle B (adjust a u) A F) (g : Overlap.Cocycle B (adjust a u) A G)
attribute [local instance] Line.oneScalars

open ANNS.ChapterIII.Kazama
variable [CompactSpace X] [ConnectedSpace X] (hn : ¬ IsOfFinAddOrder (line P))

example (n : ℤ) : Ringed.Descent.lineClass (powerSheaf P u p n)
    (Twist.invertible B (Line.cover P) (closed_power (adjust_closed p.closed u) (-n))) =
    (-n) • line P := power_picard P u p n

example (n : ℤ) (w : firstClass P u h r p f = firstClass P u h r p g) :
    coeffClass P u r p f n = coeffClass P u r p g n := independent P u h r p f g w n

example {c : HOne P A} (w : Represented P A c) (d : D ≤ A) (n : ℤ) :
    Line.coefficient P u h q p (restrict_represented P d w) n = Line.coefficient P u h r p w n :=
  coefficient_restriction P u h r p q d w n

example {c : HOne P A} (w : Represented P A c) (k : Line.alpha P h = 1) :
    c = 0 ↔ ∀ n, Line.coefficient P u h r p w n = 0 :=
  class_full P u h r p hn w k

example {c : HOne P ⊤} (w : Represented P ⊤ c) (k : 0 < Line.alpha P h) :
    c = 0 ↔ ∀ n, Line.coefficient P u h plane p w n = 0 :=
  class_plane P u h p hn w k

example {c : HOne P starPlane} (w : Represented P starPlane c) (k : 0 < Line.alpha P h) :
    c = 0 ↔ ∀ n, Line.coefficient P u h punctured p w n = 0 :=
  class_star P u h p hn w k

example (b : Bool) {R S : ℝ} (hr : 0 < R) (hs : 0 < S) (k : S < Line.alpha P h * R)
    {c : HOne P (disc b R)} (w : Represented P (disc b R) c)
    (z : ∀ n, Line.coefficient P u h (disk b hr) p w n = 0) :
    Bump.restriction (complex P) (Scalar.unitSheaf P.total)
      (domain_mono P (Overlap.Inside.disk b hr hs (alpha_bounds P h hn).2 k.le).1) 1 c = 0 :=
  (class_disc P u h p hn b hr hs k.le w).mpr z

example (l : Line.Leray P A) (c : HOne P A) (k : Line.alpha P h = 1) :
    c = 0 ↔ ∀ n, Line.coefficient P u h r p (represented_of_leray P l c) n = 0 :=
  class_full P u h r p hn _ k
