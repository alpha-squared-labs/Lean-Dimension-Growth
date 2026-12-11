/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricFreeLine
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointReducedPhaseBounds
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Affine charts for relative free integration in `Claim.nonsplitOrthogonality`. The equations
and all open conditions of the original mask remain in each chart ring. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {K : Type} [Field K] {m f : ℕ}

/-- Earlier slopes vanish, and the chosen slope is inverted together
with all of the original mask's inequations. -/
def unitChart (C : Chart K m) (v : Fin f → Poly K m) (i : Fin f) : Chart K m :=
  ⟨C.equations ++ List.ofFn (fun j : Fin i.val ↦ v ⟨j.val,j.isLt.trans i.isLt⟩), v i :: C.inequations⟩

def incidenceChart (C : Chart K m) (v : Fin f → Poly K m) : Chart K m :=
  ⟨C.equations ++ List.ofFn v,C.inequations⟩

theorem unitChart_carrier (C : Chart K m) (v : Fin f → Poly K m) (i : Fin f) (z : Vec K m) :
    z∈(unitChart C v i).carrier ↔ z∈C.carrier ∧ eval z (v i)≠0 ∧ ∀ j < i,eval z (v j)=0 := by
  simp only [unitChart,Chart.carrier,Set.mem_ofPred_eq,
    List.forall_mem_ofFn_iff,List.forall_mem_append,List.forall_mem_cons]
  constructor
  · rintro ⟨⟨closed,prior⟩,nonzero,opens⟩
    exact ⟨⟨closed,opens⟩,nonzero,fun j hj ↦ prior ⟨j.val,hj⟩⟩
  · rintro ⟨⟨closed,opens⟩,nonzero,prior⟩
    exact ⟨⟨closed,fun j ↦ prior _ j.isLt⟩,nonzero,opens⟩

theorem incidenceChart_carrier (C : Chart K m) (v : Fin f → Poly K m) (z : Vec K m) :
    z∈(incidenceChart C v).carrier ↔ z∈C.carrier ∧ ∀ i,eval z (v i)=0 := by
  simp only [incidenceChart,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,List.forall_mem_ofFn_iff]
  tauto

theorem unitChart_unique (C : Chart K m) (v : Fin f → Poly K m) (z : Vec K m) (hz : z∈C.carrier)
    (moving : ∃i,eval z (v i)≠0) : ∃! i,z∈(unitChart C v i).carrier := by
  classical
  let A := Finset.univ.filter (fun i ↦ eval z (v i)≠0)
  have ne : A.Nonempty := by obtain ⟨i,hi⟩ := moving;exact ⟨i,by simpa [A]⟩
  let i := A.min' ne
  have smallest : i∈A := A.min'_mem ne
  have ni : eval z (v i)≠0 := (Finset.mem_filter.mp smallest).2
  have least (j) (nj : eval z (v j)≠0) : i≤j :=
    A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nj⟩)
  refine ⟨i,(unitChart_carrier ..).mpr ⟨hz,ni,fun j hj ↦ by_contra fun nj ↦ (least j nj).not_gt hj⟩,?_⟩
  intro j hj
  obtain ⟨_,nj,prior⟩ := (unitChart_carrier ..).mp hj
  exact le_antisymm (le_of_not_gt fun lt ↦ ni (prior i lt)) (least j nj)

/-- Adjoining the pivot equations preserves uniform bounds, including
the original mask and the new nonvanishing coefficient. -/
theorem freeCharts_bounded (C : Chart K m) (v : Fin f → Poly K m) {b d : ℕ}
    (width : C.bounded b) (degree : ∀i,(v i).totalDegree≤d) :
    (incidenceChart C v).bounded (b+f+d+1) ∧ ∀i,(unitChart C v i).bounded (b+f+d+1) := by
  obtain ⟨count,coeff⟩ := width
  constructor
  · refine ⟨by simp [incidenceChart];omega,?_⟩
    intro P mem
    simp only [incidenceChart,List.mem_append,List.mem_ofFn] at mem
    rcases mem with (hp|⟨i,rfl⟩)|hp
    · exact (coeff P (List.mem_append_left _ hp)).trans (by omega)
    · exact (degree i).trans (by omega)
    · exact (coeff P (List.mem_append_right _ hp)).trans (by omega)
  · intro i
    refine ⟨by simp [unitChart];omega,?_⟩
    intro P mem
    simp only [unitChart,List.mem_append,List.mem_cons,List.mem_ofFn] at mem
    rcases mem with (hp|⟨j,rfl⟩)|(rfl|hp)
    · exact (coeff P (List.mem_append_left _ hp)).trans (by omega)
    · exact (degree _).trans (by omega)
    · exact (degree i).trans (by omega)
    · exact (coeff P (List.mem_append_right _ hp)).trans (by omega)

/-- The affine coordinate ring for any chart is obtained by imposing all
closed equations and inverting the product of all its open equations. -/
abbrev chartEquations (C : Chart K m) := Ideal.span {P : Poly K m | P∈C.equations}
abbrev chartRing (C : Chart K m) :=
  Localization.Away (Ideal.Quotient.mk (chartEquations C) C.inequations.prod)

def chartMap (C : Chart K m) : Poly K m →+* chartRing C :=
  (algebraMap (Poly K m ⧸ chartEquations C) (chartRing C)).comp (Ideal.Quotient.mk _)

theorem chartMap_equation (C : Chart K m) {P : Poly K m} (mem : P∈C.equations) :
    chartMap C P=0 := by
  change algebraMap _ (chartRing C) (Ideal.Quotient.mk (chartEquations C) P)=0
  have z : Ideal.Quotient.mk (chartEquations C) P=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span mem)
  exact (congrArg (algebraMap _ (chartRing C)) z).trans (map_zero _)

theorem chartMap_inequation (C : Chart K m) {P : Poly K m} (mem : P∈C.inequations) :
    IsUnit (chartMap C P) := by
  have unit : IsUnit (chartMap C C.inequations.prod) := IsLocalization.Away.algebraMap_isUnit (S:=chartRing C) (Ideal.Quotient.mk (chartEquations C) C.inequations.prod)
  exact isUnit_of_dvd_unit (map_dvd (chartMap C) (List.dvd_prod mem)) unit

/-- For every field-valued point of the chart, its evaluation factors
through the very quotient and localization used for the phase change. -/
theorem chartMap_point (C : Chart K m) (z : Vec K m) (hz : z∈C.carrier) :
    ∃ φ : chartRing C →+* K,φ.comp (chartMap C)=eval z := by
  let I := chartEquations C
  have van : I≤RingHom.ker (eval z) := Ideal.span_le.mpr (fun p hp ↦ hz.1 p hp)
  let φ := Ideal.Quotient.lift I (eval z) (fun _ hp ↦ van hp)
  have invert : IsUnit (φ (Ideal.Quotient.mk I C.inequations.prod)) := by
    change IsUnit (eval z C.inequations.prod)
    rw [map_list_prod]
    exact isUnit_iff_ne_zero.mpr (List.prod_ne_zero (by intro hz0;obtain ⟨p,hp,e⟩ := List.mem_map.mp hz0;exact hz.2 p hp e))
  let ψ := IsLocalization.Away.lift (S:=chartRing C) _ invert
  refine ⟨ψ,RingHom.ext fun p ↦ ?_⟩
  exact IsLocalization.Away.lift_eq _ invert (Ideal.Quotient.mk I p)

theorem chartMap_point_iff (C : Chart K m) (z : Vec K m) :
    z∈C.carrier ↔ ∃ φ : chartRing C →+* K,φ.comp (chartMap C)=eval z := by
  refine ⟨chartMap_point C z,?_⟩
  rintro ⟨φ,hφ⟩
  obtain ⟨a,b⟩ : (∀ p∈C.equations,φ (chartMap C p)=0) ∧
      (∀ p∈C.inequations,φ (chartMap C p)≠0) :=
    ⟨fun p hp ↦ (congrArg φ (chartMap_equation C hp)).trans φ.map_zero,
      fun p hp ↦ ((chartMap_inequation C hp).map φ).ne_zero⟩
  exact ⟨fun p hp ↦ (DFunLike.congr_fun hφ p).symm.trans (a p hp),
    fun p hp ↦ (DFunLike.congr_fun hφ p) ▸ b p hp⟩

/-- On this entire affine chart the original nonconstant Artin–Schreier
cover is normalized over the base ring. The unit survives adjoining
the other free coordinates and all subsequent base changes. -/
theorem chart_phaseNormalization (C : Chart K m) (v : Fin f → Poly K m) (i : Fin f)
    (k : Type) [Field k] [Fintype k] {A : Type} [CommRing A]
    (ρ : chartRing (unitChart C v i) →+* A) (r : A) :
    let c := ρ (chartMap (unitChart C v i) (v i))
    ∃ (u : Aˣ), (u:A)=c ∧ ∃ e : ArtinSchreierTwist.Cover k (Polynomial.X : Polynomial A) ≃+*
      ArtinSchreierTwist.Cover k (Polynomial.C (u:A)*Polynomial.X+Polynomial.C r),
        (∀ a : Polynomial A,e (AdjoinRoot.of (ArtinSchreierTwist.equation k Polynomial.X) a)=
          AdjoinRoot.of _ (ArtinSchreierTwist.endpointAffineParameter u r a)) ∧
        e (ArtinSchreierTwist.generator k Polynomial.X)=ArtinSchreierTwist.generator k _ := by
  intro c
  obtain ⟨u,hu⟩ := (chartMap_inequation (unitChart C v i) (P:=v i) (by simp [unitChart])).map ρ
  obtain ⟨e,base,root⟩ := ArtinSchreierTwist.endpointAffineParameter_cover k u r
  change (u:A)=c at hu
  exact ⟨u,hu,e,base,root⟩

end DimensionGrowth.EndpointOrthogonality
