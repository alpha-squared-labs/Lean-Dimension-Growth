/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Algebra.Module.Projective

/-!
# Eigenvalues of Frobenius on coinvariants as left eigenvectors

Let `τ : Γ → GL_m(F)` be a matrix representation, `H ⊴ Γ` and `φ ∈ Γ`.  A root `z`, in an
algebraically closed extension `K` of `F`, of the characteristic polynomial of `φ` on the
`H`-coinvariants of `τ` is the eigenvalue of a nonzero row vector `v ∈ K^m` which is fixed by
`τ(H)`: `v τ(h) = v` for `h ∈ H` and `v τ(φ) = z v`. Consequently, if `g ∈ φ ^ d H`, then `z ^ d`
is a root of the characteristic polynomial of `τ(g)`.

## Main results

* `Stacks.EtaleCohomology.exists_vecMul_eq_of_isRoot_coinvariantsFrobenius`: a root of the
  characteristic polynomial of `φ` on the coinvariants is the eigenvalue of an `H`-invariant row
  vector.
* `Stacks.EtaleCohomology.isRoot_charpoly_pow_of_isRoot_coinvariantsFrobenius`: for `g ∈ φ ^ d H`,
  the `d`-th power of such a root is a root of the characteristic polynomial of `τ(g)`.
-/

@[expose] public noncomputable section

open Polynomial Matrix

namespace Stacks.EtaleCohomology

section Representation
variable {Γ : Type*} [Group Γ] {R : Type*} [CommRing R] {m : ℕ}

/-- A matrix representation `τ : Γ → GL_m(R)` as a representation on `R^m`. -/
public def matrixRepresentation (τ : Γ →* GL (Fin m) R) : Representation R Γ (Fin m → R) :=
  (Matrix.toLinAlgEquiv' (R := R) (n := Fin m)).toRingEquiv.toMonoidHom.comp
    ((Units.coeHom _).comp τ)

/-- `matrixRepresentation τ g v` is the matrix-vector product `τ g *ᵥ v`. -/
public theorem matrixRepresentation_apply (τ : Γ →* GL (Fin m) R) (g : Γ) (v : Fin m → R) :
    matrixRepresentation τ g v = Matrix.mulVec (τ g : Matrix (Fin m) (Fin m) R) v :=
  rfl

variable (H : Subgroup Γ) [H.Normal]

/-- **The action of `φ` on the `H`-coinvariants** of a representation `τ` of `Γ`, for `H` normal
in `Γ`: `ρ(φ)` preserves the span of the `ρ(h) v - v`. -/
public def coinvariantsFrobenius (τ : Γ →* GL (Fin m) R) (φ : Γ) :
    Module.End R (Representation.Coinvariants
      ((matrixRepresentation τ).comp H.subtype : Representation R H (Fin m → R))) :=
  Representation.Coinvariants.lift _
    (Representation.Coinvariants.mk _ ∘ₗ matrixRepresentation τ φ) fun h => by
      refine LinearMap.ext fun v => ?_
      change Representation.Coinvariants.mk _ (matrixRepresentation τ φ
          (matrixRepresentation τ h v)) =
        Representation.Coinvariants.mk _ (matrixRepresentation τ φ v)
      rw [← mul_apply_eq_comp, ← map_mul, show φ * (h : Γ) = (φ * h * φ⁻¹) * φ by group,
        map_mul, mul_apply_eq_comp]
      exact Representation.Coinvariants.mk_self_apply _
        (⟨φ * h * φ⁻¹, Subgroup.Normal.conj_mem _ h.property φ⟩ : H) _

end Representation

variable {Γ : Type*} [Group Γ] {F : Type*} [Field F] {m : ℕ} (H : Subgroup Γ) [H.Normal]

/-- Mapping a product of matrices along a ring homomorphism commutes with row-vector action. -/
private theorem vecMul_map_mul {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {l n o : Type*}
    [Fintype l] [Fintype n] (v : l → S) (A : Matrix l n R) (B : Matrix n o R) :
    v ᵥ* (A * B).map f = (v ᵥ* A.map f) ᵥ* B.map f := by
  rw [Matrix.map_mul, Matrix.vecMul_vecMul]

/-- If `z ∈ K` is a root of the characteristic polynomial of `φ` acting on the `H`-coinvariants of
`τ`, then there is a nonzero row vector `v ∈ K^m` with `v τ(h) = v` for all `h ∈ H` and
`v τ(φ) = z v`. -/
public theorem exists_vecMul_eq_of_isRoot_coinvariantsFrobenius {K : Type*} [Field K]
    [Algebra F K] (τ : Γ →* GL (Fin m) F) (φ : Γ) {z : K}
    (hz : ((LinearMap.charpoly (coinvariantsFrobenius H τ φ)).map (algebraMap F K)).IsRoot z) :
    ∃ v : Fin m → K, v ≠ 0 ∧
      (∀ h ∈ H, v ᵥ* (τ h : Matrix (Fin m) (Fin m) F).map (algebraMap F K) = v) ∧
      v ᵥ* (τ φ : Matrix (Fin m) (Fin m) F).map (algebraMap F K) = z • v := by
  classical
  set ρH : Representation F H (Fin m → F) := (matrixRepresentation τ).comp H.subtype
  set Q := Representation.Coinvariants ρH
  set mk : (Fin m → F) →ₗ[F] Q := Representation.Coinvariants.mk ρH
  set f := coinvariantsFrobenius H τ φ
  set b := Module.finBasis F Q
  set M := LinearMap.toMatrix b b f
  set Pm : Matrix (Fin (Module.finrank F Q)) (Fin m) F := LinearMap.toMatrix (Pi.basisFun F _) b mk
  have hmkH : ∀ h ∈ H, mk ∘ₗ Matrix.mulVecLin (τ h : Matrix (Fin m) (Fin m) F) = mk := fun h hh =>
    LinearMap.ext (Representation.Coinvariants.mk_self_apply ρH ⟨h, hh⟩)
  have hmkφ : f ∘ₗ mk = mk ∘ₗ Matrix.mulVecLin (τ φ : Matrix (Fin m) (Fin m) F) := rfl
  have hPH : ∀ h ∈ H, Pm * (τ h : Matrix (Fin m) (Fin m) F) = Pm := by
    intro h hh
    have := congrArg (LinearMap.toMatrix (Pi.basisFun F _) b) (hmkH h hh)
    rwa [LinearMap.toMatrix_comp _ (Pi.basisFun F _), LinearMap.toMatrix_eq_toMatrix',
      Matrix.toMatrix'_mulVecLin] at this
  have hPφ : M * Pm = Pm * (τ φ : Matrix (Fin m) (Fin m) F) := by
    have := congrArg (LinearMap.toMatrix (Pi.basisFun F _) b) hmkφ
    rwa [LinearMap.toMatrix_comp _ b, LinearMap.toMatrix_comp _ (Pi.basisFun F _),
      LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin] at this
  obtain ⟨s, hs⟩ := mk.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Representation.Coinvariants.mk_surjective ρH))
  set S : Matrix (Fin m) (Fin (Module.finrank F Q)) F := LinearMap.toMatrix b (Pi.basisFun F _) s
  have hPS : Pm * S = 1 := by
    have := congrArg (LinearMap.toMatrix b b) hs
    rwa [LinearMap.toMatrix_comp _ (Pi.basisFun F _), LinearMap.toMatrix_id] at this
  have hroot : ((M.map (algebraMap F K))ᵀ).charpoly.IsRoot z := by
    rwa [Matrix.charpoly_transpose, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]
  rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
  obtain ⟨w, hw⟩ := hroot.exists_hasEigenvector
  have hw' : w ᵥ* M.map (algebraMap F K) = z • w := by
    rw [← Matrix.mulVec_transpose, ← Matrix.mulVecLin_apply]
    exact hw.apply_eq_smul
  refine ⟨w ᵥ* Pm.map (algebraMap F K), ?_, fun h hh => ?_, ?_⟩
  · intro h0
    have := congrArg (· ᵥ* S.map (algebraMap F K)) h0
    rw [← vecMul_map_mul, hPS, Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one,
      Matrix.zero_vecMul] at this
    exact hw.2 this
  · rw [← vecMul_map_mul, hPH h hh]
  · rw [← vecMul_map_mul, ← hPφ, vecMul_map_mul, hw', Matrix.smul_vecMul]

/-- If `g ∈ φ ^ d H`, then for every root `z` along `ι` of the characteristic polynomial of `φ` on
the `H`-coinvariants of `τ`, `z ^ d` is a root along `ι` of the characteristic polynomial of
`τ g`. -/
public theorem isRoot_charpoly_pow_of_isRoot_coinvariantsFrobenius (ι : F →+* ℂ)
    (τ : Γ →* GL (Fin m) F) (φ : Γ) {g : Γ} {d : ℕ} (hg : (φ ^ d)⁻¹ * g ∈ H) {z : ℂ}
    (hz : ((LinearMap.charpoly (coinvariantsFrobenius H τ φ)).map ι).IsRoot z) :
    (((τ g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).charpoly.map ι).IsRoot (z ^ d) := by
  classical
  let : Algebra F ℂ := ι.toAlgebra
  obtain ⟨v, hv0, hvH, hvφ⟩ := exists_vecMul_eq_of_isRoot_coinvariantsFrobenius (K := ℂ) H τ φ hz
  have hpow : ∀ k : ℕ, v ᵥ* (τ (φ ^ k) : Matrix (Fin m) (Fin m) F).map ι = z ^ k • v := by
    intro k
    induction k with
    | zero => simp [Matrix.map_one _ (map_zero ι) (map_one ι)]
    | succ k ih =>
      rw [pow_succ, map_mul, Units.val_mul, vecMul_map_mul, ih, Matrix.smul_vecMul]
      change z ^ k • (v ᵥ* (τ φ : Matrix (Fin m) (Fin m) F).map (algebraMap F ℂ)) = _
      rw [hvφ, smul_smul, pow_succ]
  have hgv : v ᵥ* (τ g : Matrix (Fin m) (Fin m) F).map ι = z ^ d • v := by
    have hg' : g = φ ^ d * ((φ ^ d)⁻¹ * g) := by group
    rw [hg', map_mul, Units.val_mul, vecMul_map_mul, hpow, Matrix.smul_vecMul]
    exact congrArg _ (hvH _ hg)
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_transpose,
    ← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
    Matrix.mulVec_transpose]
  exact ⟨hgv, hv0⟩

section Scalar

variable {F : Type*} [Field F]

/-- The roots of the characteristic polynomial of `c • f` are `c` times those of `f`. -/
public theorem isRoot_charpoly_div_of_isRoot_charpoly_smul {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (ι : F →+* ℂ) (f : Module.End F V) {c : F} (hc : c ≠ 0)
    {a : ℂ} (ha : ((c • f).charpoly.map ι).IsRoot a) : (f.charpoly.map ι).IsRoot (a / ι c) := by
  classical
  set b := Module.finBasis F V
  set M := LinearMap.toMatrix b b f
  have hcM : LinearMap.toMatrix b b (c • f) = c • M := map_smul _ _ _
  have hmap : (c • M).map ι = ι c • M.map ι := by
    ext i j
    simp
  rw [← LinearMap.charpoly_toMatrix (c • f) b, hcM, ← Matrix.charpoly_map, hmap,
    ← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at ha
  rw [← LinearMap.charpoly_toMatrix f b, ← Matrix.charpoly_map, ← Matrix.charpoly_mulVecLin,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  refine ⟨?_, hv.2⟩
  calc (M.map ι) *ᵥ v = (ι c)⁻¹ • (ι c • ((M.map ι) *ᵥ v)) := by
        rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero ι).mpr hc), one_smul]
    _ = (a / ι c) • v := by rw [← Matrix.smul_mulVec, hv.1, smul_smul, div_eq_inv_mul]

end Scalar

end Stacks.EtaleCohomology

end
