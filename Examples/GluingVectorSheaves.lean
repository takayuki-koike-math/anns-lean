import ANNS.ChapterII.RankDescentLine
import ANNS.ChapterII.RankDescentReflexive

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.Modules Ringed.RankDescent
open scoped Matrix
universe u
variable {X : AlgebraicGeometry.RingedSpace.{u}} {M N : Modules.Mod X} {r s : ℕ}

-- A family of matrices gᵢⱼ on intersections satisfying the triple-overlap relation.
example (g : Cocycle X r) : Rank g.moduleSheaf r := g.rank
example (g : Cocycle X r) : g.frames.transition = g := g.recovers

-- Choose frames from the rank hypothesis and recover the same sheaf.
example (h : Rank M r) : M ≅ (Frames.ofRank h).transition.moduleSheaf :=
  (Frames.ofRank h).recovery

-- Isomorphisms use invertible changes of frames, over the common refinement.
example (g g' : Cocycle X r) : (g.moduleSheaf ≅ g'.moduleSheaf) ≃ g.Gauge g' :=
  g.isoEquiv g'

-- Morphisms may have arbitrary rectangular matrices.
example (b : Frames M r) (d : Frames N s) :
    (M ⟶ N) ≃ Cocycle.Matrices b.transition d.transition := b.homEquiv d

-- The classification is a bijection of sets in arbitrary rank.
example (X : AlgebraicGeometry.RingedSpace.{u}) (r : ℕ) :
    Classes X r ≃ Cocycles X r := classification X r

example (b : Frames M r) (i j : b.I) {T : Opens X} (h : T ≤ b.U i) (k : T ≤ b.U j) :
    (b.dual.transition.g i j h k).val = ((b.transition.g i j h k)⁻¹).valᵀ :=
  b.dual_transition i j h k

-- The evaluation morphism on the sheafified tensor product.
example (h : Modules.Invertible M) : IsIso (InternalHom.evaluation M) :=
  evaluation_isIso h

example (h : FiniteLocallyFree M) : M ≅ InternalHom.dual (InternalHom.dual M) :=
  bidualIso h
