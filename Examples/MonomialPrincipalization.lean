import ANNS.ChapterIII.MonomialPrincipalization

section Example0
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}

example (h : IsComplexManifold R) (a : ∀ x, Nonempty (Axes D x)) : Boundary D :=
  of_axes h a

example (b : Boundary D) (hx : x ∈ stratum D C) :
    ∃ m, Nonempty (Aligned D C x m C.card) := b.align hx rfl

example (b : Boundary D) (hc : C.Nonempty) :
    Smooth R (stratum D C) ∧ PureCodim R (stratum D C) C.card := b.regular hc

example (b : Boundary D) (C : Finset ι) : Simple R (selected D C) := b.simple C

example (b : Boundary D) (hc : C.Nonempty) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π (stratum D C) := by
  obtain ⟨T,π,a,_⟩ := b.blow hc
  exact ⟨T,π,a⟩

example (Ω : Opens (H m)) : Simple (model Ω) (selected (plane Ω) Finset.univ) :=
  (coordinate_boundary Ω).simple _

example (Ω : Opens (H 5)) :
    PureCodim (model Ω) (stratum (plane Ω) {0,2,4}) 3 := by
  have h := ((coordinate_boundary Ω).regular
    (show ({0,2,4} : Finset (Fin 5)).Nonempty from ⟨0,by simp⟩)).2
  rw [show ({0,2,4} : Finset (Fin 5)).card = 3 by decide] at h
  exact h

end
end Example0

section Example1
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
open Set
open scoped Classical
set_option autoImplicit false
variable {ι σ : Type} {E : Faces ι} {w : σ → ι → ℕ}

example [Finite ι] (u v : ι → ℕ) : PairPlan E u v := pair_plan E u v

example [Finite ι] [Finite σ] [Nonempty σ] : Plan E w := finite_plan E w

example [Finite ι] [Finite σ] [Nonempty σ] :
    ∃ n, ∀ A : Faces ι, A ⊆ E → Schedule A w n := by
  obtain ⟨n,h⟩ := finite_schedule E w
  exact ⟨n,fun _ ha => h.subset ha⟩

example (d : Fin 3 → ℕ) (A : Faces (Fin 3)) :
    ∃ n, Schedule A (fun t : Fin 3 => fun i => if i = t then d i else 0) n :=
  finite_schedule _ _

example (A : Faces (Fin 3)) :
    Schedule A (fun t : Fin 3 => fun i => if i = t then 1 else 0) 1 := by
  let w (t i : Fin 3) : ℕ := if i = t then 1 else 0
  change Schedule A w (0+1)
  apply Schedule.step Finset.univ (by decide) (fun t => ⟨t,Finset.mem_univ t,by simp [w]⟩)
  apply Schedule.finish
  rintro s ⟨_,_,_,_,i,_,hi⟩
  refine ⟨i,fun t j hj => ?_⟩
  cases j with
  | some j =>
    have he : j ≠ i := fun h => hi (h ▸ hj)
    simp [update,raise,w,he]
  | none => simp [update,raise,w]

end Example1

section Example2
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}

variable {a : Form R Z x m (n+1)} {b : Aligned D C x m (n+1)}

example (hd : BlowsUp (vanishing R Z) π) (e : π.val.base y = x) :
    Nonempty (Panel π y a) := panel_at a hd e

example (c : Panel π y b.chart) (q : c.dom) :
    c.map.val.base q ∉ upstairs π D C (some c.index.val) := c.missing q

example (h : Boundary D) (hc : C.Nonempty) (d : Stage π (stratum D C)) :
    Refines (faces D) C (faces (upstairs π D C)) := h.refines hc (universal d)

example (h : Boundary D) (hc : C.Nonempty) (d : Stage π (stratum D C)) :
    stratum (oldFamily π D C) C = ∅ := h.disjoint hc d

example [Finite ι] (h : Boundary D) (hc : C.Nonempty) (d : Stage π (stratum D C))
    (B : Finset ι) : Simple T (strict π (stratum D C) (selected D B)) := h.strict_simple hc d B

example [Finite ι] (h : Boundary D) (hc : C.Nonempty) (d : Stage π (stratum D C)) :
    Boundary (upstairs π D C) := h.up hc d

example (Ω : Opens (H 4)) :
    ∃ (T : LocRingSpC) (π : T ⟶ model Ω), Stage π (stratum (plane Ω) {0,1,3}) ∧
      Boundary (upstairs π (plane Ω) {0,1,3}) ∧
      Refines (faces (plane Ω)) {0,1,3} (faces (upstairs π (plane Ω) {0,1,3})) :=
  (coordinate_boundary Ω).next ⟨0,by simp⟩

end
end Example2

section Example3
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Adapted AnalyticGeometry.Codimension Crossings
variable {m : ℕ}

open StrictBlowup.RegularCenter
variable {k : ℕ}

variable {K : Set R.space}

open ANNS.ChapterIII.ComplexTangent Monomial
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι} {Ω : Opens (H m)}

variable {a : Form R Z x m (n+1)} {b : Aligned D C x m (n+1)}

open Filter
open scoped Topology Classical
variable [Fintype ι] {w : σ → ι → ℕ}

attribute [local instance] OpenLift.incl_open

example (e : Presented I D w) (h : Boundary D) (hc : Hit w C) :
    stratum D C ⊆ I.support := e.contains h hc

example (h : Boundary D) (d : Stage π (stratum D C)) (i : ι) (hi : i ∈ C) :
    Ideal.map (Pullback.sharp π y) (branch D (π.val.base y) i) =
      branch (upstairs π D C) y (some i) * branch (upstairs π D C) y none :=
  h.pull_tied d hi y

example (e : Presented I D w) (h : Boundary D) (hc : C.Nonempty) (d : Stage π (stratum D C)) :
    Presented (extendIdeal π I) (upstairs π D C) (update C w) := e.up h hc d

example [Nonempty σ] (h : Boundary D) (e : Presented I D w)
    (hf : LocallyFinitelyGenerated I.asModule) (s : Schedule (faces D) w n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π I.support n ∧ LogResolution I π :=
  s.execute subset_rfl h e hf

example [Finite σ] [Nonempty σ] (h : Boundary D) (e : Presented I D w)
    (hf : LocallyFinitelyGenerated I.asModule) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π :=
  e.resolve h hf

example [Finite σ] [Nonempty σ] (h : Boundary D) (e : Presented I D w)
    (hf : LocallyFinitelyGenerated I.asModule) (U : Opens R.space) :
    ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict I U) π := by
  obtain ⟨_,_,f⟩ := e.uniform h hf
  obtain ⟨T,π,_,a⟩ := f (inclusion R U)
  exact ⟨T,π,a⟩

example [Finite σ] [Nonempty σ] (h : Boundary D) (e : Presented I D w)
    (hf : LocallyFinitelyGenerated I.asModule) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := monomial_2_71 h hf e K

end
end Example3
