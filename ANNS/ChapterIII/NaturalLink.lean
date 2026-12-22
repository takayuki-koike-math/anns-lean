module

public import ANNS.ChapterIII.NaturalMark

/-! # ANNS III.2.71–72. Density of the punctured curve and the link between successive orders -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {ψ : ℂ → ℂ} {D : Set (surface φ).space} {b : S ⟶ surface φ}

variable {O : Opens ℂ} {j : ℕ} {w : ℂ} {r₀ : ℂ → ℂ}

theorem dense_off (h : c ∈ O) (j : ℕ) :
    Dense ({mark h j} : Set (testSpace O c j).space)ᶜ := by
  intro z
  by_cases e : z = mark h j
  · subst z
    have u := arc_tendsto h j (s := 1) (by simp)
    apply mem_closure_of_tendsto (u.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (O.isOpen.mem_nhds h)] with w hw t d
    have l := congrArg (fun p => coords p 0) (show arc h j (s := 1) (by simp) w = mark h j from d)
    rw [arc_coords h j _ t,mark_coords] at l
    exact hw l
  exact subset_closure e

def compressPoint (c : ℂ) (p : H 2) : H 2 := pair (p 0) ((p 0 - c) * p 1)

def compress (O : Opens ℂ) (c : ℂ) : model (band O) ⟶ model (band O) :=
  Atlas.morphism (A := domain (band O)) (B := domain (band O))
    (F := fun p => ⟨compressPoint c p.val,p.property⟩)
    (fun p => (domain_map_iff (u := compressPoint c) p (fun _ => rfl)).mpr
      (pair_analytic (projection 0 _) (((projection 0 _).sub analyticAt_const).mul (projection 1 _))))

theorem maps (z : (testSpace O c j).space) :
    (up O c j ≫ compress O c).val.base z ∈ shape O c (j+1) := by
  change ((coords z 0 - c) * coords z 1)^2 = ((coords z 0 - c)^(j+1+1))^2
  have a : (coords z 1)^2 = ((coords z 0 - c)^(j+1))^2 := member (shape_analytic O c j) z
  rw [mul_pow,a,pow_succ (coords z 0 - c) (j+1),mul_pow,mul_comm]

def link (O : Opens ℂ) (c : ℂ) (j : ℕ) : testSpace O c j ⟶ testSpace O c (j+1) :=
  into (R := model (band O)) (A := shape O c (j+1)) (test_complex O c j)
    (test_reduced O c j) (up O c j ≫ compress O c) maps

theorem link_coords (z : (testSpace O c j).space) :
    coords ((link O c j).val.base z) = compressPoint c (coords z) :=
  congrArg (fun p : band O => p.val) (into_base (R := model (band O))
    (A := shape O c (j+1)) (test_complex O c j) (test_reduced O c j)
      (up O c j ≫ compress O c) maps z)

theorem link_mark (h : c ∈ O) (j : ℕ) : (link O c j).val.base (mark h j) = mark h (j+1) :=
  mark_unique h (by rw [link_coords,mark_coords]; rfl)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
