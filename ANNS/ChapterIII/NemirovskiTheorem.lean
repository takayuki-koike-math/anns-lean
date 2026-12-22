module

public import ANNS.ChapterIII.NemirovskiBoundary

/-! # ANNS III.2.191. Nemirovski's theorem for Stein domains in complex surfaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry Plurisubharmonic Plurisubharmonic.Strict
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n : ℕ}
variable {ψ f : X → ℝ} {U W : Opens X} {V M : Set X} {b : A.Pure n}

variable [T2Space X] [SecondCountableTopology X]

/-- Only a strict potential on the negative side near the boundary is needed. -/
theorem boundary_obstruction (b : A.Pure 2) (ne : (frontier (U : Set X)).Nonempty)
    (k : IsCompact (frontier (U : Set X))) (l : LeviLeaf.Flat A (frontier (U : Set X)))
    (o : IsOpen V) (i : frontier (U : Set X) ⊆ V) (h : A.RealCOn ∞ ψ V)
    (p : A.PshOn (Plane.ofReal ψ) V)
    (s : ∀ x ∈ V, x ∈ U ↔ ψ x < 0)
    (z : ∀ x ∈ V, x ∈ frontier (U : Set X) ↔ ψ x = 0)
    (r : ∀ x ∈ frontier (U : Set X), RegularPoint A ψ x)
    (d : A.RealCOn ∞ f (V ∩ U)) (q : A.StrictPshOn (Plane.ofReal f) (V ∩ U)) : False := by
  let _ := A.locallyCompact
  let D := V ∩ interior {x | RegularPoint A ψ x}
  have j : frontier (U : Set X) ⊆ D :=
    fun x hx => ⟨i hx,mem_interior_iff_mem_nhds.mpr ((r x hx).near (h x (i hx)))⟩
  have c : ContinuousOn ψ V := fun x hx => (h x hx).continuousAt.continuousWithinAt
  obtain ⟨W,t,w,a,ha,hk⟩ := collar k (o.inter isOpen_interior) j
    (c.mono inter_subset_left) (fun x hx => (z x hx.1).mpr)
  have v : (W : Set X) ⊆ V := w.trans inter_subset_left
  have u : A.RealCOn ∞ ψ W := fun x hx => h x (v hx)
  have g : ∀ x ∈ W, RegularPoint A ψ x := fun _ hx => interior_subset (w hx).2
  have m : (A.openAtlas W).RealCOn ∞ ((W : Set X).domRestrict ψ) univ :=
    fun x _ => (real_open b x).mpr (u x.val x.property)
  have hp : (A.openAtlas W).PshOn (Plane.ofReal ((W : Set X).domRestrict ψ)) univ :=
    fun x _ => psh_open b x (p _ (v x.property))
  obtain ⟨x,hx⟩ := ne
  have y := strip_nonempty W.isOpen (c.mono v) hx (t hx)
    ((z x (i hx)).mp hx) (fun y hy => (s y (v hy)).mp) ha
  have e : ∀ y ∈ strip ((W : Set X).domRestrict ψ) a, y.val ∈ V ∩ (U : Set X) :=
    fun y hy => ⟨v y.property,(s y.val (v y.property)).mpr hy.2⟩
  apply no_strict (Atlas.open_pure b W) (smooth_real m)
    (flat_boundary b u l (fun x hx => z x (v hx)) g) hk y (f:=(W : Set X).domRestrict f)
  · exact fun y hy => ((real_open b y).mpr (d _ (e y hy))).continuousAt.continuousWithinAt
  exact fun y hy => test (Atlas.open_pure b W) m hp
    (regular_open b y (u _ y.property) (g _ y.property))
    ((real_open b y).mpr (d _ (e y hy))) ((strict_open b y).mpr (q _ (e y hy)))

/-- Theorem III.2.191. The ambient domain need not be relatively compact.
    A function given just on V is represented by any extension off V. -/
theorem theorem_2_191 (b : A.Pure 2) (s : SteinSpace (A.object.restrict U))
    (ne : (frontier (U : Set X)).Nonempty) (k : IsCompact (frontier (U : Set X)))
    (l : LeviLeaf.Flat A (frontier (U : Set X))) :
    ¬ ∃ (V : Set X) (ψ : X → ℝ), IsOpen V ∧ frontier (U : Set X) ⊆ V ∧
      A.RealCOn ∞ ψ V ∧ A.PshOn (Plane.ofReal ψ) V ∧
      (∀ x ∈ V, x ∈ U ↔ ψ x < 0) ∧
      (∀ x ∈ V, x ∈ frontier (U : Set X) ↔ ψ x = 0) ∧
      ∀ x ∈ frontier (U : Set X), RegularPoint A ψ x := by
  rintro ⟨V,ψ,o,i,h,p,d,z,r⟩
  obtain ⟨f,g,q⟩ := ambient_strict b s
  exact boundary_obstruction b ne k l o i h p d z r (f:=f)
    (fun x hx => g x hx.2) (fun x hx => q x hx.2)

end ANNS.ChapterIII.Nemirovski
