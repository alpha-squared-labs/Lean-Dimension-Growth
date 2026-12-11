/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeFreeCharts

/-! The original geometric endpoint mask, both residue scalars and all
the free-coefficient incidence equations belong to the same charts. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

def freeCoefficientPolynomial (h l : Vec k n) (i : Fin f) : Poly (Alg k) (t+2) :=
  E.scalarSlicePolynomial h l (Pi.single i 1)-E.scalarSlicePolynomial h l 0

theorem freeCoefficientPolynomial_eval (h l : Vec k n) (i : Fin f) (z : Vec (Alg k) (t+2)) :
    eval z (E.freeCoefficientPolynomial h l i)=E.freeCoefficient h l z i := by
  simp only [freeCoefficientPolynomial,map_sub,E.scalarSlicePolynomial_eval,E.scalarLift_value h l true]
  change Pi.single i 1 ⬝ᵥ _+_-(0 ⬝ᵥ _+_)=_
  rw [single_one_dotProduct,zero_dotProduct,zero_add,add_sub_cancel_right]

theorem freeCoefficientPolynomial_degree (h l : Vec k n) (i : Fin f) :
    (E.freeCoefficientPolynomial h l i).totalDegree≤4 :=
  (totalDegree_sub ..).trans (max_le (E.scalarSlicePolynomial_degree ..) (E.scalarSlicePolynomial_degree ..))

/-- A bounded list of affine charts for the original mask at both endpoints.
Inside each chart the reduced incidence is a closed locus and every other
point belongs to exactly one principal-open pivot stratum. -/
theorem maskedFreeCharts (n f t b : ℕ) : ∃ B,∀ (k : Type) [Field k]
    (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool),complexity E.openSet b →
    let v := E.freeCoefficientPolynomial h l
    ∃ parts : List (Chart (Alg k) (t+2)),parts.length≤B ∧ (∀ C∈parts,C.bounded B) ∧
      (∀ z,E.scalarLift 0 z∈(E.originalScalarPhase h l pair).domain 0 ↔ ∃ C∈parts,z∈C.carrier) ∧
      (∀ z,z∈(E.reduced h l pair).domain 0 ↔ ∃ C∈parts,z∈(incidenceChart C v).carrier) ∧
      ∀ C∈parts,∀ z∈C.carrier,z∉(E.reduced h l pair).domain 0 ↔ ∃! i,z∈(unitChart C v i).carrier := by
  obtain ⟨A,bounded⟩ := originalScalarPhase_bounded n b
  refine ⟨(t+2)+A,?_⟩
  intro k _ E h l pair mask v
  let original := E.originalScalarPhase h l pair
  have cx : complexity (original.domain 0) A := by
    have geom := (bounded k f t E h l pair mask).1.fibre (0 : Vec (Alg k) 0)
    convert geom using 1
    ext z
    change z∈original.domain 0 ↔ (fun j ↦ Fin.append (0 : Vec (Alg k) 0) z (j.natAdd 0))∈original.domain 0
    simp only [Fin.append_right]
  obtain ⟨_,parts,length,width,cover⟩ := complexity_linearPullback E.scalarZeroSection cx
  have maskEq (z) : E.scalarLift 0 z∈original.domain 0 ↔ ∃ C∈parts,z∈C.carrier :=
    Set.ext_iff.mp cover z
  have zero (z) : E.freeCoefficient h l z=0 ↔ ∀i,eval z (v i)=0 := by
    simp only [v,freeCoefficientPolynomial_eval,funext_iff,Pi.zero_apply]
  refine ⟨parts,length,width,maskEq,?_,?_⟩
  · intro z
    rw [E.reduced_domain_coefficient,maskEq,zero]
    constructor
    · rintro ⟨⟨C,hC,hz⟩,van⟩
      exact ⟨C,hC,(incidenceChart_carrier ..).mpr ⟨hz,van⟩⟩
    · rintro ⟨C,hC,hz⟩
      obtain ⟨inside,van⟩ := (incidenceChart_carrier ..).mp hz
      exact ⟨⟨C,hC,inside⟩,van⟩
  · intro C hC z hz
    have inside := (maskEq z).mpr ⟨C,hC,hz⟩
    rw [E.reduced_domain_coefficient,zero]
    constructor
    · intro off
      apply unitChart_unique C v z hz
      by_contra! van
      exact off ⟨inside,van⟩
    · rintro ⟨i,hit,_⟩ ⟨_,van⟩
      exact ((unitChart_carrier ..).mp hit).2.1 (van i)

end DimensionGrowth.Endpoint
