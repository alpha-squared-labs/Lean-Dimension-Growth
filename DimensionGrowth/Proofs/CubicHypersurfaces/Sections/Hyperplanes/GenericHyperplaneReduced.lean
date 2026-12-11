/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneDifferential
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! A geometrically nonzero partial derivative of an irreducible equation
excludes all repeated geometric factors. A shear makes both the original
equation and a proposed repeated factor separable in the same coordinate. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k l : Type} [Field k] [Field l] {n : ℕ}

private theorem irreduciblePolynomial_separableOver {R U : Type} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] [Field U] (ψ : R →+* U) (inj : Function.Injective ψ)
    {f : Polynomial R} (irr : Irreducible f) (df : f.derivative ≠ 0) : (f.map ψ).Separable := by
  let T := FractionRing R
  let ι := algebraMap R T
  let θ : T →+* U := IsFractionRing.lift inj
  have agree : θ.comp ι = ψ := RingHom.ext fun _ ↦ IsFractionRing.lift_algebraMap inj _
  have prim := irr.isPrimitive (mt Polynomial.derivative_of_natDegree_zero df)
  have irT : Irreducible (f.map ι) := (prim.irreducible_iff_irreducible_map_fraction_map (K:=T)).mp irr
  have sep : (f.map ι).Separable := (Polynomial.separable_iff_derivative_ne_zero irT).mpr (by
    rw [Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R T)).mpr df)
  have s := sep.map (f:=θ)
  rwa [Polynomial.map_map,agree] at s

/-- Restricting to a coordinate in which both derivatives are nonzero
detects a repeated factor after any extension of the coefficient field. -/
private theorem noRepeatedFactor_inCoordinate (φ : k →+* l)
    {F : Poly k (n+1)} {H : Poly l (n+1)} {i : Fin (n+1)}
    (irr : Irreducible F) (df : pderiv i F ≠ 0) (dh : pderiv i H ≠ 0) :
    ¬H*H ∣ map φ F := by
  let R := Poly k n
  let S := Poly l n
  let U := FractionRing S
  let f := finSuccEquiv' k i F
  let h := finSuccEquiv' l i H
  let κ := algebraMap S U
  let ψ : R →+* U := κ.comp (map φ)
  have injectU := IsFractionRing.injective S U
  have inj : Function.Injective ψ := injectU.comp (map_injective φ φ.injective)
  have df' : f.derivative ≠ 0 := by
    rw [show f.derivative = _ from (finSuccEquiv'_pderiv F i).symm]
    exact (map_ne_zero_iff _ (finSuccEquiv' k i).injective).mpr df
  have dh' : h.derivative ≠ 0 := by
    rw [show h.derivative = _ from (finSuccEquiv'_pderiv H i).symm]
    exact (map_ne_zero_iff _ (finSuccEquiv' l i).injective).mpr dh
  have ir : Irreducible f := (MulEquiv.irreducible_iff (finSuccEquiv' k i).toMulEquiv).mpr irr
  have square : Squarefree (f.map ψ) := (irreduciblePolynomial_separableOver ψ inj ir df').squarefree
  rintro ⟨A,eq⟩
  have divide : h.map κ * h.map κ ∣ f.map ψ := by
    have eq' := congrArg (finSuccEquiv' l i) eq
    rw [finSuccEquiv'_map,map_mul,map_mul] at eq'
    have mapped := congrArg (Polynomial.map κ) eq'
    rw [Polynomial.map_map,Polynomial.map_mul,Polynomial.map_mul] at mapped
    exact ⟨(finSuccEquiv' l i A).map κ,mapped⟩
  have zero := Polynomial.derivative_of_natDegree_zero (Polynomial.natDegree_eq_zero_of_isUnit (square _ divide))
  rw [Polynomial.derivative_map] at zero
  exact (Polynomial.map_ne_zero_iff injectU).mpr dh' zero

private def coordinateShift {m : ℕ} (i j : Fin m) (s : k) : Poly k m →ₐ[k] Poly k m :=
  aeval (fun a ↦ if a=j then X j + C s*X i else X a)

private def coordinateShiftEquiv {m : ℕ} {i j : Fin m} (ne : i≠j) (s : k) : Poly k m ≃ₐ[k] Poly k m := by
  have inv (a : k) : (coordinateShift i j (-a)).comp (coordinateShift i j a) = AlgHom.id k _ := by
    ext z : 1
    by_cases eq : z=j
    · subst z
      simp [coordinateShift,ne,add_assoc]
    · simp [coordinateShift,eq]
  exact AlgEquiv.ofAlgHom (coordinateShift i j s) (coordinateShift i j (-s)) (by simpa using inv (-s)) (inv s)

private theorem coordinateShift_map {m : ℕ} (i j : Fin m) (φ : k →+* l) (F : Poly k m) :
    coordinateShift i j (1:l) (map φ F) = map φ (coordinateShift i j (1:k) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [coordinateShift]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f a hf =>
    simp only [map_mul,map_X,hf]
    congr 1
    by_cases eq : a=j <;> simp [coordinateShift,eq]

private theorem coordinateShift_pderiv {m : ℕ} {i j : Fin m} (ne : i≠j) (F : Poly k m) :
    pderiv i (coordinateShift i j (1:k) F) =
      coordinateShift i j 1 (pderiv i F) + coordinateShift i j 1 (pderiv j F) := by
  classical
  let u (a : Fin m) : Poly k m := if a=j then X j + C (1:k)*X i else X a
  have d (a : Fin m) : pderiv i (u a) = (if a=i then 1 else 0) + (if a=j then 1 else 0) := by
    by_cases eq : a=j
    · subst a
      simp [u,pderiv_X,Ne.symm ne]
    · by_cases same : a=i
      · subst a
        simp [u,ne]
      · simp [u,eq,same,pderiv_X]
  change pderiv i (aeval u F) = _
  rw [pderiv_aeval]
  simp_rw [d,mul_add]
  rw [Finset.sum_add_distrib]
  simp [mul_ite,Finset.sum_ite_eq',u,coordinateShift]

/-- An irreducible hypersurface with a nonzero partial derivative is
geometrically reduced, in every characteristic. -/
theorem geometric_squarefree_of_irreducible_pderiv {F : Poly k (n+1)}
    (irr : Irreducible F) (deriv : ∃ i,pderiv i F ≠ 0) : Squarefree (geometric F) := by
  let φ := algebraMap k (Alg k)
  have nz : map φ F ≠ 0 := (map_ne_zero_iff _ (map_injective φ φ.injective)).mpr irr.ne_zero
  apply (squarefree_iff_no_irreducibles nz).mpr
  intro H hH divides
  obtain ⟨i,df⟩ := deriv
  obtain ⟨j,dh⟩ := algebraicallyClosed_irreducible_exists_pderiv hH
  by_cases sameH : pderiv i H = 0
  · by_cases sameF : pderiv j F = 0
    · have ne : i≠j := fun eq ↦ df (eq ▸ sameF)
      let e := coordinateShiftEquiv (k:=k) ne 1
      let a := coordinateShiftEquiv (k:=Alg k) ne 1
      have irr' : Irreducible (e F) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr irr
      have df' : pderiv i (e F) ≠ 0 := by
        change pderiv i (coordinateShift i j 1 F) ≠ 0
        rw [coordinateShift_pderiv ne,sameF,map_zero,add_zero]
        exact (map_ne_zero_iff e e.injective).mpr df
      have dh' : pderiv i (a H) ≠ 0 := by
        change pderiv i (coordinateShift i j 1 H) ≠ 0
        rw [coordinateShift_pderiv ne,sameH,map_zero,zero_add]
        exact (map_ne_zero_iff a a.injective).mpr dh
      apply noRepeatedFactor_inCoordinate φ irr' df' dh'
      have mapped := map_dvd a.toRingHom divides
      change a (H*H) ∣ coordinateShift i j 1 (map φ F) at mapped
      rwa [map_mul,coordinateShift_map] at mapped
    · exact noRepeatedFactor_inCoordinate φ irr sameF dh divides
  · exact noRepeatedFactor_inCoordinate φ irr df sameH divides

/-- Geometric reducedness of the generic hyperplane equation. The base
change here is to the algebraic closure of the parameter function field. -/
theorem genericHyperplaneSlice_squarefree {F : Poly k ((n+1)+1)} (irr : Irreducible (geometric F)) :
    Squarefree (genericHyperplaneSlice F) := by
  obtain ⟨i,d⟩ := genericHyperplaneSlice_exists_pderiv irr
  let G := functionFieldHyperplaneSlice F
  have dg : pderiv i G ≠ 0 := by
    intro z
    apply d
    rw [←functionFieldHyperplaneSlice_geometric]
    change pderiv i (map _ G) = 0
    rw [pderiv_map,z,map_zero]
  rw [←functionFieldHyperplaneSlice_geometric]
  exact geometric_squarefree_of_irreducible_pderiv
    (functionFieldHyperplaneSlice_irreducible (irreducible_of_geometric irr)) ⟨i,dg⟩

/-- For a generic hyperplane of a geometrically integral hypersurface,
set-theoretic irreducibility of its geometric support suffices. -/
theorem genericHyperplaneSlice_irreducible_of_support {F : Poly k ((n+1)+1)} (irr : Irreducible (geometric F))
    (support : (vanishingIdeal (Alg (FractionRing (Poly k ((n+1)+1))))
      (zeroLocus (Alg (FractionRing (Poly k ((n+1)+1)))) (Ideal.span {genericHyperplaneSlice F}))).IsPrime) :
    Irreducible (genericHyperplaneSlice F) := by
  let G := genericHyperplaneSlice F
  have sq : Squarefree G := genericHyperplaneSlice_squarefree irr
  have red := isRadical_iff_span_singleton.mp sq.isRadical
  rw [vanishingIdeal_zeroLocus_eq_radical,red.radical] at support
  obtain ⟨i,di⟩ := genericHyperplaneSlice_exists_pderiv irr
  have nz : G ≠ 0 := fun z ↦ di (by rw [show genericHyperplaneSlice F=0 from z,map_zero])
  exact ((Ideal.span_singleton_prime nz).mp support).irreducible

end DimensionGrowth
