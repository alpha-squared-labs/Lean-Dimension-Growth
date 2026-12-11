/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.AbsoluteIrreducibleSmoothPoint
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Marking the generic point of a hypersurface. Ordinary irreducibility
after this specified extension of scalars suffices for geometric
irreducibility, since the marked point is rational and smooth. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k l : Type} [Field k] [Field l] {n : ℕ}

private theorem irreducible_of_fieldMap (φ : k →+* l) {G : Poly k n} (h : Irreducible (map φ G)) :
    Irreducible G := by
  have reflect (A : Poly k n) (u : IsUnit (map φ A)) : IsUnit A := by
    obtain ⟨c,d⟩ := isUnit_iff_totalDegree_of_isReduced.mp u
    apply isUnit_iff_totalDegree_of_isReduced.mpr
    exact ⟨isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ φ.injective).mp (by simpa only [coeff_map] using c.ne_zero)),
      by simpa only [totalDegree,support_map_of_injective _ φ.injective] using d⟩
  refine ⟨fun u ↦ h.not_isUnit (u.map (map φ)),?_⟩
  rintro A B rfl
  exact (h.isUnit_or_isUnit (map_mul (map φ) A B)).imp (reflect A) (reflect B)

/-- Geometric irreducibility can be checked after any extension of the
original field. The comparison is made over the two algebraic closures. -/
theorem geometric_irreducible_of_fieldExtension (φ : k →+* l) {G : Poly k n}
    (h : Irreducible (geometric (map φ G))) : Irreducible (geometric G) := by
  let ι := (algebraMap l (Alg l)).comp φ
  let _ := ι.toAlgebra
  let j : Alg k →ₐ[k] Alg l := IsAlgClosed.lift
  apply irreducible_of_fieldMap j.toRingHom
  change Irreducible (map j.toRingHom (map (algebraMap k (Alg k)) G))
  rw [map_map,show j.toRingHom.comp (algebraMap k (Alg k))=ι from RingHom.ext j.commutes]
  change Irreducible (map ((algebraMap l (Alg l)).comp φ) G)
  rwa [←map_map]

/-- The coefficient field is the actual fraction field of the coordinate
ring of G. This tests ordinary irreducibility of a second copy of G. -/
def irreducibleAtOwnFunctionField (G : Poly k n) (irr : Irreducible G) : Prop :=
  let I := Ideal.span ({G} : Set (Poly k n))
  let _ : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let A := Poly k n ⧸ I
  Irreducible (map ((algebraMap A (FractionRing A)).comp (algebraMap k A)) G)

theorem geometric_irreducible_of_markedGenericPoint (G : Poly k (n+1)) (irr : Irreducible G)
    (deriv : ∃ i,pderiv i G ≠0) (marked : irreducibleAtOwnFunctionField G irr) :
    Irreducible (geometric G) := by
  let R := Poly k (n+1)
  let I := Ideal.span ({G} : Set R)
  let _ : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let A := R ⧸ I
  let E := FractionRing A
  let κ := algebraMap A E
  let φ := κ.comp (algebraMap k A)
  let u := κ.comp (Ideal.Quotient.mk I)
  let p (i : Fin (n+1)) := u (X i)
  have values (f : R) : eval p (map φ f)=u f := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [map_C,eval_C]; rfl
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X a i ha => simp only [map_mul,map_X,eval_X,ha,p]
  have van (f : R) : u f=0 ↔ G∣f := by
    change κ (Ideal.Quotient.mk I f)=0 ↔ _
    rw [map_eq_zero_iff κ (IsFractionRing.injective A E),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  have on : eval p (map φ G)=0 := (values G).trans ((van G).mpr dvd_rfl)
  obtain ⟨i,di⟩ := deriv
  have top : G.totalDegree≠0 := by
    intro z
    exact di (by rw [totalDegree_eq_zero_iff_eq_C.mp z,pderiv_C])
  have sm : eval p (pderiv i (map φ G)) ≠ 0 := by
    rw [pderiv_map,values,ne_eq,van]
    intro div
    have low := totalDegree_le_of_dvd_of_isDomain div di
    have high := totalDegree_pderiv_le i G
    omega
  exact geometric_irreducible_of_fieldExtension φ
    (geometric_irreducible_of_smoothRationalPoint (map φ G) marked p on sm)

/-- The remaining Bertini assertion involves ordinary irreducibility over
the function field of the first incident point on the generic section. -/
theorem genericHyperplaneSlice_irreducible_of_marked {F : Poly k ((n+1)+1)} (irr : Irreducible (geometric F))
    (marked : irreducibleAtOwnFunctionField (functionFieldHyperplaneSlice F)
      (functionFieldHyperplaneSlice_irreducible (irreducible_of_geometric irr))) : Irreducible (genericHyperplaneSlice F) := by
  obtain ⟨i,d⟩ := genericHyperplaneSlice_exists_pderiv irr
  rw [←functionFieldHyperplaneSlice_geometric] at d ⊢
  apply geometric_irreducible_of_markedGenericPoint _ _ _ marked
  refine ⟨i,fun z ↦ d ?_⟩
  change pderiv i (map _ _) = 0
  rw [pderiv_map,z,map_zero]

end DimensionGrowth
