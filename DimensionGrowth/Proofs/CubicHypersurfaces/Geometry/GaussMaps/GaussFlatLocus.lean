/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussRatios
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! A proper cut containing the flat locus of a cubic hypersurface.
If every degree-five tangent test vanished at the generic point, all
gradient ratios would be constants. As the derivatives have degree
two, this would make them proportional already in the polynomial
ring, contradicting the number of essential variables. -/

public noncomputable section
open Module MvPolynomial
open scoped BigOperators nonZeroDivisors
namespace DimensionGrowth

theorem tangentPolarTest_baseChange {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (F : Poly k n) (j : Fin n) (u : Fin n → Fin 3) (x : Vec E n) :
    aeval x (tangentPolarTest F j (quadraticGridPoint u)) =
      eval (tangentDirectionMap (gradientAt (map (algebraMap k E) F) x) j (quadraticGridPoint u))
        (polar (map (algebraMap k E) F) x) := by
  let g := gradientAt (map (algebraMap k E) F) x
  let h : Vec E n := quadraticGridPoint u
  have coords (l) : aeval x (tangentTestCoords F j (quadraticGridPoint u) l) =
      tangentDirectionMap g j h l := by
    by_cases eq : l = j <;> simp [tangentTestCoords, tangentDirectionMap_apply, g, h, gradientAt_map,
      quadraticGridPoint, dot, eq]
  have comp (P : Poly k n) : aeval x (aeval (tangentTestCoords F j (quadraticGridPoint u)) P) =
      aeval (R := k) (tangentDirectionMap g j h) P := by
    rw [comp_aeval_apply]
    simp only [coords]
  simp only [tangentPolarTest, map_sum, map_mul, aeval_X, comp, polar, smul_eq_C_mul, eval_C,
    pderiv_map, eval_map]
  rfl

/-- Some degree-five test cuts the affine cubic properly, uniformly
over all characteristic-zero algebraically closed fields. The same
test vanishes at every point where the tangent polar is identically
zero. -/
theorem cubicNonflatCertificate {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (irr : Irreducible F) (essential : 2 ≤ effective F) :
    ∃ (j : Fin n) (u : Fin n → Fin 3), ¬ F ∣ tangentPolarTest F j (quadraticGridPoint u) := by
  classical
  obtain ⟨j, nz⟩ : ∃ j, pderiv j F ≠ 0 := by
    by_contra! hz
    have eq := hom.sum_X_mul_pderiv
    simp only [hz, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at eq
    exact irr.ne_zero ((mul_eq_zero.mp eq.symm).resolve_left (by norm_num))
  let I := Ideal.span {F}
  let : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let R := Poly k n ⧸ I
  let E := FractionRing R
  let : Algebra.EssFiniteType R E := Algebra.EssFiniteType.of_isLocalization E R⁰
  let : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k R E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let q := (IsScalarTower.toAlgHom k R E).comp (Ideal.Quotient.mkₐ k I)
  let x (i : Fin n) := q (X i)
  have ae : aeval x = q := by ext i; simp [x]
  have kernel (P : Poly k n) : aeval x P = 0 ↔ F ∣ P := by
    rw [ae]
    change algebraMap R E (Ideal.Quotient.mk I P) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R E), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  have small {P : Poly k n} (deg : P.totalDegree ≤ 2) (dv : F ∣ P) : P = 0 := by
    by_contra np
    have le := totalDegree_le_of_dvd_of_isDomain dv np
    rw [hom.totalDegree irr.ne_zero] at le
    omega
  have der (i : Fin n) : (pderiv i F).totalDegree ≤ 2 :=
    (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).totalDegree_le
  have hj : aeval x (pderiv j F) ≠ 0 := fun zero ↦ nz (small (der j) ((kernel _).mp zero))
  refine ⟨j, ?_⟩
  by_contra! bad
  let G := map (algebraMap k E) F
  have hg : gradientAt G x j ≠ 0 := by simpa only [G, gradientAt_map] using hj
  have flat (v) (hv : dot v (gradientAt G x) = 0) : eval v (polar G x) = 0 := by
    by_contra ne
    obtain ⟨u, hu⟩ := (tangentQuadric_tests _ j hg (cubicPolar_homogeneous (hom.map _) x)).mp ⟨v, hv, ne⟩
    exact hu ((tangentPolarTest_baseChange F j u x).symm.trans ((kernel _).mpr (bad u)))
  choose c hc using gaussRatios_constant_of_flat hom x ((kernel F).mpr dvd_rfl) j hj flat
  have prop (i) : pderiv i F = c i • pderiv j F := by
    rw [smul_eq_C_mul, ← sub_eq_zero]
    apply small ((totalDegree_sub ..).trans (max_le (der i) ((totalDegree_mul ..).trans (by simp [der]))))
    apply (kernel _).mp
    rw [map_sub, map_mul, aeval_C, hc, div_mul_cancel₀ _ hj, sub_self]
  have sub : Submodule.span k (Set.range (fun i ↦ pderiv i F)) ≤ Submodule.span k {pderiv j F} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change pderiv i F ∈ Submodule.span k {pderiv j F}
    rw [prop i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have rank := Submodule.finrank_mono sub
  rw [finrank_span_singleton nz] at rank
  exact (by change 2 ≤ finrank k (Submodule.span k (Set.range (fun i ↦ pderiv i F))) at essential; omega)

/-- Over a characteristic-zero algebraically closed field the affine
cone of flat points on an irreducible cubic fourfold has dimension at
most four. The test giving the proper cut has degree at most five. -/
theorem flatCubicPoint_dimension {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {F : Poly k 6}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (essential : 2 ≤ effective F) :
    dimAtMost {x | eval x F = 0 ∧ ∀ v : Vec k 6, dot v (gradientAt F x) = 0 → eval v (polar F x) = 0} 4 := by
  let S := {x | eval x F = 0 ∧ ∀ v : Vec k 6, dot v (gradientAt F x) = 0 → eval v (polar F x) = 0}
  obtain ⟨j, u, proper⟩ := cubicNonflatCertificate hom irr essential
  rcases S.eq_empty_or_nonempty with empty | nonempty
  · exact Or.inl empty
  obtain ⟨d, dim, le⟩ := properIntersection_dimension F _ irr proper S nonempty (fun _ h ↦ h.1)
    (fun x hx ↦ (tangentPolarTest_value F j (quadraticGridPoint u) x).trans
      (hx.2 _ (tangentDirection_orthogonal _ j _)))
  exact Or.inr ⟨d, dim, by omega⟩

end DimensionGrowth
