/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanRestriction
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Recognition of the maximal components in singular codimension two.
After the spanning, hyperplane and linear cases, only a quadric in a
codimension-two span remains. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem singularSpan_of_fullDimension {F : Poly k n} {Z : Set (Vec k n)}
    (sing : Z ⊆ singularCone F) (dim : affineDim Z = finrank k (Submodule.span k Z)) :
    (Submodule.span k Z : Set _) ⊆ singularCone F := by
  obtain ⟨L,J,inv,rangeL,image,span,dimension⟩ := spanCoordinates Z
  have extend (p : Poly k n) (zero : ∀ x ∈ Z, eval x p=0) :
      ∀ x ∈ Submodule.span k Z, eval x p=0 := by
    rintro x hx
    obtain ⟨a,rfl⟩ := rangeL.symm ▸ hx
    by_contra nz
    have nonzero : linearPullback L p ≠ 0 := fun eq ↦
      nz ((eval_linearPullback L a p).symm.trans (eq ▸ map_zero _))
    have drop := dimension_drop_of_equation (L ⁻¹' Z) _ nonzero
      (fun a ha ↦ (eval_linearPullback L a p).trans (zero _ ha))
    rw [dimension,dim] at drop
    exact Nat.not_succ_le_self _ (by exact_mod_cast drop)
  exact fun x hx ↦ ⟨extend F (fun a ha ↦ (sing ha).1) x hx,
    fun i ↦ extend (pderiv i F) (fun a ha ↦ (sing ha).2 i) x hx⟩

/-- A component of singular codimension two cannot span a hyperplane
of a geometrically integral cubic. On that hyperplane it has codimension
two, so its singular cubic restriction would have to vanish. -/
theorem codimTwo_noHyperplaneSpan (hilbert : Claim.quadraticIdealOfSpan) {K : Type} [Field K] [CharZero K]
    {F : Poly K n} (geo : geoForm 3 F) (codim : singularCodim F 2) : ¬spanCase F 1 := by
  rintro ⟨Z,comp,width⟩
  obtain ⟨d,dim,ambient⟩ := codim
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  let S := Submodule.span (Alg K) Z
  have cubic := geo.1.map (algebraMap K (Alg K))
  obtain ⟨L,J,inv,rangeL,image,full,dimension⟩ := spanCoordinates Z
  have zero := codimensionTwoSpan_restriction hilbert cubic comp dim L J inv image full dimension (by omega)
  obtain ⟨x,hx,nz⟩ := irreducibleCubic_properHyperplane (geometric F) cubic geo.2 S (by
    change finrank (Alg K) (Submodule.span (Alg K) Z)=m; omega)
  obtain ⟨a,rfl⟩ := (show x ∈ L.range from rangeL.symm ▸ (show x ∈ Submodule.span (Alg K) Z from hx))
  exact nz ((eval_linearPullback L a _).symm.trans (zero ▸ map_zero _))

/-- In the high-effective-rank branch a maximal linear component supplies
at least five independent ternary quadrics. Every remaining cubic has a
transverse quadric flag of rank at least three on its original span. -/
theorem codimTwo_componentCases (hilbert : Claim.quadraticIdealOfSpan) {K : Type} [Field K] [CharZero K]
    {F : Poly K n} (geo : geoForm 3 F) (codim : singularCodim F 2) :
    effective F ≤ 7 ∨ withNormal F 3 (fun f _ ↦ 5 ≤ f) ∨
      ∃ (Z : Set (Vec (Alg K) n)) (A H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        maxSingularComponent (geometric F) Z ∧ finrank (Alg K) (Submodule.span (Alg K) Z)+2=n ∧
        3≤R ∧ normalFlag (geometric F) A (Submodule.span (Alg K) Z) H R := by
  by_cases low : effective F ≤ 7
  · exact Or.inl low
  have cubic : (geometric F).IsHomogeneous 3 := geo.1.map _
  obtain ⟨Z,comp⟩ := cubic_maxSingularComponent (geometric F) cubic
  let S := Submodule.span (Alg K) Z
  obtain ⟨d,dim,ambient⟩ := codim
  have lower : d ≤ finrank (Alg K) S := by
    have le := affineDim_mono (Submodule.subset_span : Z ⊆ (S : Set _))
    rw [comp.2.2.2,dim,subspace_affineDim] at le
    exact_mod_cast le
  have upper : finrank (Alg K) S ≤ n := S.finrank_le.trans_eq (finrank_fin_fun (Alg K))
  have full : finrank (Alg K) S ≠ n := by
    intro eq
    have six := hilbert.2 K n F geo ⟨d,dim,ambient⟩ ⟨Z,comp,by simpa [S] using eq⟩
    omega
  have noHyper : finrank (Alg K) S + 1 ≠ n := fun eq ↦
    codimTwo_noHyperplaneSpan hilbert geo ⟨d,dim,ambient⟩ ⟨Z,comp,eq⟩
  by_cases linear : d=finrank (Alg K) S
  · have inside := singularSpan_of_fullDimension comp.2.2.1 (comp.2.2.2.trans (dim.trans (congrArg _ linear)))
    obtain ⟨f,M,model,rank⟩ := singularSpace_normalModel cubic S (t:=3) (by omega) inside
    have base : effective (geometric F) = effective F := effective_baseChange F
    rw [base] at rank
    exact Or.inr (Or.inl ⟨f,M,model,by omega⟩)
  have width : d+1=finrank (Alg K) S := by omega
  obtain ⟨A,H,R,rank,flag⟩ := singularComponent_normalFlag cubic Z comp dim width
  exact Or.inr (Or.inr ⟨Z,A,H,R,comp,by change finrank (Alg K) S+2=n; omega,rank,flag⟩)

end DimensionGrowth
