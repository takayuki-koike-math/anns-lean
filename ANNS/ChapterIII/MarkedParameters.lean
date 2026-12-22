module

public import ANNS.ChapterIII.MarkedCoordinates
public import ANNS.ChapterIII.HolomorphicDimension

/-! # ANNS III.2.71–72. Normal coordinate prime ideals on coordinate subspaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

open Oka.Grauert.Coordinate

theorem normal_prime (p : Ω) (v : Fin r → Fin m) :
    (Ideal.span (Set.range fun j => parameter p (v j))).IsPrime := by
  let J := Ideal.span (Set.range fun j => parameter p (v j))
  let e := center p
  have he : J.map e.toRingHom = Oka.Grauert.Coordinate.ideal (List.ofFn v) := by
    unfold J
    rw [Ideal.map_span]
    apply congrArg Ideal.span
    ext a
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact List.mem_map.mpr ⟨_,List.mem_ofFn.mpr (mem_range_self j),
        (Crossings.translates p (v j)).symm⟩
    intro ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ⟨_,mem_range_self j,Crossings.translates p (v j)⟩
  change J.IsPrime
  rw [← J.comap_map_of_bijective e.toRingHom e.bijective,he]
  let _ := Dimension.coordinate_prime (List.ofFn v)
  infer_instance

def flat (Ω : Opens (H m)) (v : Fin r → Fin m) : Set (model Ω).space :=
  {z : Ω | ∀ j, z.val (v j) = 0}

theorem flat_zeroSet (Ω : Opens (H m)) (v : Fin r → Fin m) :
    flat Ω v = ZeroSet (R := model Ω) (U := ⊤) (fun j => coord Ω (v j)) := by
  ext p
  change (∀ j, (show Ω from p).val (v j) = 0) ↔ _
  constructor
  · intro h
    exact ⟨trivial,fun j => (coord_value (Ω := Ω) p (v j)).trans (h j)⟩
  rintro ⟨_,h⟩ j
  exact (coord_value (Ω := Ω) p (v j)).symm.trans (h j)

theorem flat_ideal {v : Fin r → Fin m} (p : Ω) (hp : (p : (model Ω).space) ∈ flat Ω v) :
    (vanishing (model Ω) (flat Ω v)).atPoint p =
      Ideal.span (Set.range fun j => parameter p (v j)) := by
  have eq (j : Fin r) : globalGerm (model Ω) p (coord Ω (v j)) = parameter p (v j) := by
    rw [parameter,hp j,map_zero,sub_zero]
  rw [flat_zeroSet,formula_157 (example_2_31_i (example_2_3_domain Ω)) _ (by trivial : p ∈ (⊤ : Opens Ω))]
  change (Ideal.span (Set.range fun j => globalGerm (model Ω) p (coord Ω (v j)))).radical = _
  simp only [eq]
  exact (normal_prime p v).isRadical.radical

def flatFrame {v : Fin r ↪ Fin m} (p : Ω)
    (hp : (p : (model Ω).space) ∈ flat Ω v) :
    Frame (constants (model Ω) p) ((vanishing (model Ω) (flat Ω v)).atPoint p) (Fin r) where
  coord j := parameter p (v j)
  gen := flat_ideal p hp
  dir j := partialAt p (v j)
  delta i j := by
    rw [partial_parameter]
    by_cases e : i = j <;> simp [v.injective.eq_iff,e]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
