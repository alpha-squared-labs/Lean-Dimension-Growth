/-
The Galois twist formula is adapted from TauCeti, copyright (c) 2026
The Tau Ceti contributors, under the Apache 2.0 license.
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldDivisionSplitting
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldTsenFiniteExtension
public import Mathlib.Algebra.BrauerGroup.Defs
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldTsenFiniteExtension
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Basic
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The algebraic Brauer group of a one-variable function field over an
algebraically closed field. In a splitting over the separable closure, the
determinant of a ground-field element is fixed by Galois conjugacy. Projecting
the coefficients of the generic determinant along a linear retraction gives
an anisotropic form of degree n in n² variables for a division algebra. -/

@[expose] public noncomputable section

open scoped TensorProduct
open Module MvPolynomial Matrix
namespace DimensionGrowth.FunctionFieldTsen

variable {K D L : Type*} [Field K] [DivisionRing D] [Algebra K D] [Field L] [Algebra K L]
  {n : ℕ}

-- The Galois twist of a splitting, as in TauCeti 76161b5b,
-- Algebra/CrossedProduct/Splitting/Basic, with the current AlgEquiv constructor.
private def twist (e : L ⊗[K] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (σ : L ≃ₐ[K] L) :
    Matrix (Fin n) (Fin n) L ≃ₐ[L] Matrix (Fin n) (Fin n) L :=
  AlgEquiv.ofCommutes (σ.symm.mapMatrix.trans ((e.restrictScalars K).symm.trans
      ((Algebra.TensorProduct.congr σ .refl).trans (e.restrictScalars K)))).toRingEquiv
    fun x ↦ by
      have hx : σ.symm.mapMatrix (algebraMap L (Matrix (Fin n) (Fin n) L) x) =
          algebraMap L (Matrix (Fin n) (Fin n) L) (σ.symm x) := by
        ext i j
        simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
        split_ifs <;> simp
      simp only [AlgEquiv.coe_toRingEquiv, AlgEquiv.trans_apply, hx,
        AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, map_one, Algebra.algebraMap_self, RingHom.id_apply,
        AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      simpa [Algebra.TensorProduct.algebraMap_apply] using e.commutes x

private theorem split_det_in_base [NeZero n] [IsGalois K L]
    (e : L ⊗[K] D ≃ₐ[L] Matrix (Fin n) (Fin n) L) (a : D) :
    (e (1 ⊗ₜ a)).det ∈ Set.range (algebraMap K L) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2
  intro σ
  let m := e (1 ⊗ₜ a)
  have ht : twist e σ (m.map σ) = m := by
    change e (Algebra.TensorProduct.congr σ .refl (e.symm ((m.map σ).map σ.symm))) = m
    simp [m, Matrix.map_map, Function.comp_def]
  change σ m.det = m.det
  rw [AlgEquiv.map_det]
  exact (det_matrixAut L (twist e σ) (m.map σ)).symm.trans (congrArg Matrix.det ht)

/-- The determinant norm form of a central division algebra has no nontrivial
ground-field zero in its full coordinate space. -/
theorem division_anisotropic_form (K D : Type*) [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] :
    ∃ (n : ℕ) (_ : NeZero n), finrank K D = n ^ 2 ∧
      ∃ F : MvPolynomial (Fin (finrank K D)) K,
        F.IsHomogeneous n ∧ ∀ v, eval v F = 0 → v = 0 := by
  classical
  let L := SeparableClosure K
  obtain ⟨n, hn, dim, ⟨e⟩⟩ := division_split_over_separableClosure K D
  let b := Module.finBasis K D
  let f : D →ₐ[K] Matrix (Fin n) (Fin n) L :=
    (e.restrictScalars K).toAlgHom.comp Algebra.TensorProduct.includeRight
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (finrank K D)) L) :=
    Matrix.of fun i j ↦ ∑ u, C (f (b u) i j) * X u
  have hM : M.det.IsHomogeneous n := by
    have lin (i j : Fin n) : (M i j).IsHomogeneous 1 := by
      change (∑ u, C (f (b u) i j) * X u).IsHomogeneous 1
      exact IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_C_mul_X ..
    simpa using M.isHomogeneous_det lin
  let l := (Algebra.linearMap K L).leftInverse
  refine ⟨n, hn, dim, coordinateForm l M.det, coordinateForm_homogeneous _ hM, fun v hv ↦ ?_⟩
  let x := b.equivFun.symm v
  have ev : eval (algebraMap K L ∘ v) M.det = (f x).det := by
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    change eval (algebraMap K L ∘ v) (∑ u, C (f (b u) i j) * X u) = f x i j
    simp only [x, Basis.equivFun_symm_apply, map_sum, map_mul, eval_C, eval_X,
      Function.comp_apply, map_smul, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [Algebra.smul_def, mul_comm]
  obtain ⟨r, hr : algebraMap K L r = (f x).det⟩ := split_det_in_base e x
  rw [eval_coordinateForm, ev, ← hr] at hv
  have ret : l (algebraMap K L r) = r :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective) r
  have hz : (f x).det = 0 := by rw [← hr, ← ret, hv, map_zero]
  have hx : x = 0 := by
    by_contra nx
    exact ((f x).isUnit_iff_isUnit_det.mp ((isUnit_iff_ne_zero.mpr nx).map f)).ne_zero hz
  exact (b.equivFun.apply_symm_apply v).symm.trans ((congrArg b.equivFun hx).trans b.equivFun.map_zero)

/-- Every finite central division algebra over a finite extension of k(t)
with k algebraically closed has dimension one, in arbitrary characteristic. -/
theorem finiteExtension_division_finrank (k K D : Type*) [Field k] [IsAlgClosed k]
    [Field K] [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] : finrank K D = 1 := by
  obtain ⟨n, hn, dim, F, hom, aniso⟩ := division_anisotropic_form K D
  have pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_contra h
  have width : n < Fintype.card (Fin (finrank K D)) := by
    rw [Fintype.card_fin, dim]
    have : n ≠ 1 := fun hn ↦ h (by simp [dim, hn])
    have : 1 < n := by omega
    nlinarith
  obtain ⟨v, nv, ev⟩ := finiteExtension_C1 k F hom pos width
  exact nv (aniso v ev)

/-- Every finite-dimensional central simple algebra over a finite extension
of `k(t)` is a matrix algebra there when `k` is algebraically closed. -/
theorem finiteExtension_matrix_algebra (k K A : Type*) [Field k] [IsAlgClosed k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ (n : ℕ) (_ : NeZero n), finrank K A = n ^ 2 ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :=
  IsSimpleRing.exists_algEquiv_matrix_of_forall_nonempty_algEquiv K A fun D ↦
    ⟨(AlgEquiv.ofBijective (Algebra.ofId K D)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
        (finiteExtension_division_finrank k K D))).symm⟩

universe u v

/-- The algebraic Brauer group of a finite extension of `k(t)` vanishes for
algebraically closed `k` of any characteristic. Inseparable extensions are allowed. -/
theorem finiteExtension_brauer_subsingleton (k : Type*) [Field k] [IsAlgClosed k]
    (K : Type u) [Field K] [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] :
    Subsingleton (BrauerGroup.{u,v} K) := by
  constructor
  intro x y
  induction x, y using Quotient.inductionOn₂ with
  | _ A B =>
    obtain ⟨p, hp, _, ⟨eA⟩⟩ := finiteExtension_matrix_algebra k K A
    obtain ⟨q, hq, _, ⟨eB⟩⟩ := finiteExtension_matrix_algebra k K B
    apply Quotient.sound
    refine ⟨q, p, NeZero.ne q, NeZero.ne p, ⟨?_⟩⟩
    exact eA.mapMatrix.trans <| (Matrix.compAlgEquiv (Fin q) (Fin p) K K).trans <|
      (Matrix.reindexAlgEquiv K K (Equiv.prodComm (Fin q) (Fin p))).trans <|
        (Matrix.compAlgEquiv (Fin p) (Fin q) K K).symm.trans eB.symm.mapMatrix

end DimensionGrowth.FunctionFieldTsen
