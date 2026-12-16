import ANNS.ChapterII.GeometricDescentByRank

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.Modules Ringed.RankDescent Ringed.BundleSections
open Ringed.GeometricDescent Ringed.InternalHom Ringed.OpenRank
open AlgebraicGeometry
universe u
variable {X : RingedSpace.{u}}

-- Any disjoint open cover, including the empty space or empty members, gives an
-- equivalence of categories. There is no finiteness condition on the index type.
example {ι : Type u} (B : ι → Opens X) (hc : iSup B = ⊤)
    (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    Modules.Mod X ≌ (∀ i, Modules.Mod (subspace (restrictedRing (X := X) (B i)))) :=
  decomposition (B := B) (H := fun i ↦ restrictedRing (X := X) (B i))
    (fun i ↦ canonical (X := X) (B i)) hc hd

-- Any locally constant rank profile is allowed, with no global bound.
example (S : TopCat.{0}) :
    FiniteClasses (space (Functions.continuous S)) ≃
      Σ ρ : LocallyConstant S ℕ, ∀ r, CousinData.Vector.Classes (TopCat.of (region ρ r)) r :=
  GeometricDescent.Continuous.byRank S

variable {S : TopCat.{0}} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H S] {M N : Modules.Mod (space (smoothRing H S))}

example (h : FiniteLocallyFree M) (x : S) :
    (Smooth.byRank H S (ofFinite h)).1 x = Locus.number h x :=
  Smooth.byRank_number h x

example (h : FiniteLocallyFree M) (k : FiniteLocallyFree N) :
    (M ⟶ N) ≃ ∀ p : ℕ × ℕ, Smooth.Maps (Smooth.fromFrames h k p) (Smooth.toFrames h k p) :=
  Smooth.varyingHom h k
