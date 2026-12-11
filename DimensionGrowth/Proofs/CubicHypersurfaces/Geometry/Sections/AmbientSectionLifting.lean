/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AmbientFiveMarks
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import Mathlib.RingTheory.Nullstellensatz

/-! Lifting the marked three-space calculation to the components of
the ambient pair. Only restrictions of components that contain the
entire projected variety need to be geometrically integral and spanning. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

omit [IsAlgClosed k] in
/-- The radical of a restricted ideal cuts out precisely the
inverse image of its ambient point set. -/
theorem radicalSection_points (L : Vec k 4 →ₗ[k] Vec k n) (J : Ideal (Poly k n)) (x : Vec k 4) :
    x ∈ zeroLocus k (J.map (linearPullback L).toRingHom).radical ↔ L x∈zeroLocus k J := by
  let φ := (linearPullback L).toRingHom
  let q := vanishingIdeal k {x}
  have eq (I : Ideal (Poly k 4)) : x∈zeroLocus k I ↔ I≤q :=
    ⟨fun hx f hf ↦ (mem_vanishingIdeal_singleton_iff x f).mpr (hx f hf),
      fun h f hf ↦ (mem_vanishingIdeal_singleton_iff x f).mp (h hf)⟩
  rw [eq,(inferInstance : q.IsPrime).radical_le_iff,Ideal.map_le_iff_le_comap]
  constructor
  · intro h f hf
    exact (eval_linearPullback L x f).symm.trans ((mem_vanishingIdeal_singleton_iff x (φ f)).mp (h hf))
  · intro hx f hf
    exact (mem_vanishingIdeal_singleton_iff x (φ f)).mpr ((eval_linearPullback L x f).trans (hx f hf))

omit [IsAlgClosed k] in
private theorem pair_map (P : SpanningCubicProjection F S p) (L : Vec k 4 →ₗ[k] Vec k n) :
    (Ideal.span {P.quadric,P.residual}).map (linearPullback L).toRingHom =
      Ideal.span {linearPullback L P.quadric,linearPullback L P.residual} := by
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  rfl

/-- Each minimal component of the section through a mark comes from
an ambient component containing all of Z. If the latter has an
irreducible section, the two radical ideals agree on the three-space. -/
theorem markedSection_component (P : SpanningCubicProjection F S p) (L : Vec k 4 →ₗ[k] Vec k n)
    {T : Finset (Point k 4)} (marks : P.fiveMarks L T)
    (K : Ideal (Poly k 4)) (minK : K∈(Ideal.span {linearPullback L P.quadric,linearPullback L P.residual}).minimalPrimes)
    (met : ∃ q∈T, q∈idealPoints K)
    (integral : ∀ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, P.imageClosure⊆zeroLocus k J →
      (J.map (linearPullback L).toRingHom).radical.IsPrime) :
    ∃ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, P.imageClosure⊆zeroLocus k J ∧
      (J.map (linearPullback L).toRingHom).radical=K := by
  let φ := (linearPullback L).toRingHom
  let _ : K.IsPrime := minK.isPrime
  have le : Ideal.span {P.quadric,P.residual} ≤ K.comap φ :=
    Ideal.map_le_iff_le_comap.mp ((P.pair_map L).symm ▸ minK.le)
  obtain ⟨J,hJ,sub⟩ := Ideal.exists_minimalPrimes_le le
  have radSub := minK.isPrime.radical_le_iff.mpr (Ideal.map_le_iff_le_comap.mpr sub)
  obtain ⟨q,hq,hit⟩ := met
  have meet := (radicalSection_points L J q.rep).mp (zeroLocus_anti_mono radSub hit)
  have all := ((marks.2.2 q hq).2.2 J hJ).mp meet
  have lower := (Ideal.map_mono (f:=φ) hJ.le).trans Ideal.le_radical
  rw [P.pair_map] at lower
  exact ⟨J,hJ,all,radSub.antisymm (minK.2 ⟨integral J hJ all,lower⟩ radSub)⟩

/-- A reduced proper cut, together with integral nondegenerate
sections of the ambient components containing Z, forces two distinct
*ambient* components containing Z. The sectional cubics and their
five-point intersection are recovered at the same time. -/
theorem markedSection_twoAmbient (P : SpanningCubicProjection F S p) (wide : 4≤n)
    (L : Vec k 4 →ₗ[k] Vec k n) {T : Finset (Point k 4)} (marks : P.fiveMarks L T)
    (nz : linearPullback L P.quadric≠0) (coprime : IsRelPrime (linearPullback L P.quadric) (linearPullback L P.residual))
    (reduced : (Ideal.span {linearPullback L P.quadric,linearPullback L P.residual}).IsRadical)
    (sections : ∀ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, P.imageClosure⊆zeroLocus k J →
      let V := (J.map (linearPullback L).toRingHom).radical
      V.IsPrime ∧ ∀ f∈V, f.IsHomogeneous 1 → f=0) :
    ∃ J₁∈(Ideal.span {P.quadric,P.residual}).minimalPrimes, ∃ J₂∈(Ideal.span {P.quadric,P.residual}).minimalPrimes,
      J₁≠J₂ ∧ P.imageClosure⊆zeroLocus k J₁ ∧ P.imageClosure⊆zeroLocus k J₂ ∧
      let K₁ := (J₁.map (linearPullback L).toRingHom).radical
      let K₂ := (J₂.map (linearPullback L).toRingHom).radical
      (Ideal.span {linearPullback L P.quadric,linearPullback L P.residual}).minimalPrimes={K₁,K₂} ∧
        DimDegree K₁ 1 3 ∧ DimDegree K₂ 1 3 ∧ DimDegree (K₁⊔K₂) 0 5 ∧ idealPoints (K₁⊔K₂)=(T:Set _) := by
  let φ := (linearPullback L).toRingHom
  let D := Ideal.span {P.quadric,P.residual}
  let C := Ideal.span {linearPullback L P.quadric,linearPullback L P.residual}
  obtain ⟨⟨J,hJ,contains⟩,_⟩ := P.componentBoundary (by omega : n-4+4=n)
  let V := (J.map φ).radical
  let _ : V.IsPrime := (sections J hJ contains).1
  have below : C ≤ V := by
    change Ideal.span {linearPullback L P.quadric,linearPullback L P.residual} ≤ V
    rw [←P.pair_map]
    exact (Ideal.map_mono (f:=φ) hJ.le).trans Ideal.le_radical
  obtain ⟨I,hi,sub⟩ := Ideal.exists_minimalPrimes_le below
  have on (q) (hq : q∈T) : q ∈ idealPoints I :=
    zeroLocus_anti_mono sub ((radicalSection_points L J q.rep).mpr (contains (marks.2.2 q hq).1))
  have origin (K : Ideal (Poly k 4)) (minK : K∈C.minimalPrimes) (met : ∃ q∈T, q∈idealPoints K) :=
    P.markedSection_component L marks K minK met (fun B hb inc ↦ (sections B hb inc).1)
  have nondeg (K : Ideal (Poly k 4)) (minK : K∈C.minimalPrimes) (met : ∃ q∈T, q∈idealPoints K) :
      ∀ f∈K, f.IsHomogeneous 1 → f=0 := by
    obtain ⟨B,hB,inc,eq⟩ := origin K minK met
    exact eq ▸ (sections B hB inc).2
  obtain ⟨J',neq,exhaust,di,dj,length,support,_⟩ := projectedCubic_linearSection_twoCubics P.quadric_hom P.residual_hom
    L nz coprime reduced I hi T marks.2.1 on (fun q hq ↦ (marks.2.2 q hq).2.1) nondeg
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0<T.card by rw [marks.2.1]; decide)
  have hit : q∈idealPoints (I⊔J') := support.symm ▸ hq
  obtain ⟨B₁,hB₁,z₁,eq₁⟩ := origin I hi ⟨q,hq,on q hq⟩
  obtain ⟨B₂,hB₂,z₂,eq₂⟩ := origin J' (exhaust.symm ▸ Set.mem_insert_of_mem I (Set.mem_singleton J'))
    ⟨q,hq,zeroLocus_anti_mono (show J'≤I⊔J' from le_sup_right) hit⟩
  refine ⟨B₁,hB₁,B₂,hB₂,fun e ↦ neq (eq₁.symm.trans (e ▸ eq₂)),z₁,z₂,?_⟩
  change C.minimalPrimes={_,_} ∧ _
  simpa only [eq₁,eq₂] using And.intro exhaust ⟨di,dj,length,support⟩

end SpanningCubicProjection
end DimensionGrowth
