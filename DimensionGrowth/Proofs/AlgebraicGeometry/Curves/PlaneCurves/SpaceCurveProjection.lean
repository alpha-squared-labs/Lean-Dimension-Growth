/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveProjectionGrid
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection

/-! The affine-chart-preserving projections of the strong coefficient-height cutoff. The generic point
of the cone is taken over an algebraic closure of its function field.
Separation there gives a conductor in characteristic zero and hence an
image equation of the original embedded degree. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Finite geometric nonzero fibres have at most the embedded degree
many points, for the specific projection and equation already chosen. -/
theorem projectionGeometry_fibreBound {K : Type*} [Field K] {n m d e : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I)
    (degree : DimDegree I d e) (pos : 0 < e)
    (A : Matrix (Fin m) (Fin n) ℤ) {G : Poly K m} (image : projectionGeometry I A G)
    (y : Vec (Alg K) m) (ny : y ≠ 0) :
    (zeroLocus (Alg K) I ∩ (intMap A ⁻¹' {y})).ncard ≤ e := by
  let E := Alg K
  let J := I.map (MvPolynomial.map (algebraMap K E))
  let L := projectionForms (k := E) A
  have value (z : Vec E n) (i : Fin m) : eval z (L i) = intMap A z i := by
    simp [L,projectionForms,linForm,intMap]
  have eq : {z ∈ zeroLocus E J | ∀ i, eval z (L i) = y i} = zeroLocus E I ∩ (intMap A ⁻¹' {y}) := by
    rw [show zeroLocus E J = zeroLocus E I from zeroLocus_extend_coefficients I]
    ext z
    simp only [value,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,funext_iff]
  exact eq ▸ finiteLinearFibre_card J (projectiveIdeal_geometric_extension I hi geom)
    ((dimDegree_map_coefficients _ I hi.1).mpr degree) pos L (projectionForms_hom A) y ny
    (eq.symm ▸ image.2.2.1 y)

/-- All but e times the grid side many centres give a finite birational
projection with geometrically integral degree-e image. The conclusion
includes the actual kernel and finiteness of the coordinate algebra,
so geometric image points can be lifted after any algebraically closed
field extension. -/
theorem spaceCurve_birationalExceptions {K : Type} [Field K] [CharZero K] {e : ℕ}
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I)
    (degree : DimDegree I 1 e) (pos : 0 < e) (σ : Equiv.Perm (Fin 4)) (affine : X (σ 0) ∉ I) (T : Finset ℤ) :
    ∃ bad : Finset (ℤ × ℤ), bad.card ≤ e*T.card ∧ ∀ u ∈ T ×ˢ T, u ∉ bad →
      let A := chartCentreMatrix σ u
      Module.Finite (projectionAlgebra I (projectionForms A)) (Poly K 4 ⧸ I) ∧
      ∃ G : Poly K 3, RingHom.ker (projectionMap I A) = Ideal.span {G} ∧ geoForm e G ∧
        projectionGeometry I A G := by
  let : I.IsPrime := hi.2.1
  let R := Poly K 4 ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  let L := FractionRing R
  let E := Alg L
  let ι := (algebraMap L E).comp (algebraMap R L)
  let : Algebra K E := (ι.comp (algebraMap K R)).toAlgebra
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  let base : R →ₐ[K] E := { ι with commutes' := fun _ ↦ rfl }
  have inj : Function.Injective base := (algebraMap L E).injective.comp (IsFractionRing.injective R L)
  let pt (f : R →ₐ[K] E) (i : Fin 4) := f (q (X i))
  have evalPt (f : R →ₐ[K] E) : aeval (R := K) (pt f) = f.comp q := by ext i; simp [pt]
  have lies (f : R →ₐ[K] E) : pt f ∈ zeroLocus E I := by
    intro g hg
    rw [evalPt,AlgHom.comp_apply,show q g = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg,map_zero]
  have nonzero : pt base (σ 0) ≠ 0 := fun h ↦ affine (Ideal.Quotient.eq_zero_iff_mem.mp (inj (h.trans base.map_zero.symm)))
  let J := I.map (MvPolynomial.map (algebraMap K E))
  obtain ⟨bad,bound,good⟩ := spaceCurve_projectionExceptions J (projectiveIdeal_geometric_extension I hi geom)
    ((dimDegree_map_coefficients _ I hi.1).mpr degree) pos σ (pt base) nonzero T Int.cast_injective.injOn
  refine ⟨bad,bound,fun u hu keep ↦ ?_⟩
  let A := chartCentreMatrix σ u
  obtain ⟨centre,unique⟩ := good u hu keep
  rw [show zeroLocus E J = zeroLocus E I from zeroLocus_extend_coefficients I] at centre unique
  let B := projectionAlgebra I (projectionForms A)
  have fin : Module.Finite B R := finite_of_projectionCentre (E := E) I hi.1 _ (projectionForms_hom A)
    (fun z hz zeros ↦ centre z hz (funext fun i ↦ (aeval_projectionForms A z i (K := K)).symm.trans (zeros i)))
  let : Module.Finite B R := fin
  have cond := projection_conductor_of_unique_lift B base inj (by
    intro f agree
    have same := unique (pt f) (lies f) (funext fun i ↦ by
      change intMap A (pt f) i = intMap A (pt base) i
      rw [← aeval_projectionForms (K := K),← aeval_projectionForms (K := K),evalPt,evalPt]
      exact agree ⟨q (projectionForms A i),Algebra.subset_adjoin (Set.mem_range_self i)⟩)
    have on := (evalPt f).symm.trans ((congrArg (aeval (R := K)) same).trans (evalPt base))
    ext r
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact DFunLike.congr_fun on g)
  obtain ⟨G,kernel,hG⟩ := finiteProjection_equation I hi geom degree A fin cond
  exact ⟨fin,G,kernel,hG,projectionGeometry_of_conductor I hi A G kernel fin cond⟩

end DimensionGrowth
