/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.CohomologyTowerProjection
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticFirstFinite
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! Control of every precision of the compact arithmetic first cohomology
tower and freeness of its integral 2-adic lattice. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "Λ" => Integral k
local notation "V" n => arithmeticCompactLevel m d e n 1
local notation "D" => arithmeticCompactDiagram m d e 1
local notation "r" => fun n ↦ arithmeticCompactStep m d e n 1
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "π₀" => pencilLineProjection k
local notation "ev" n => limit.π D (op n)
local notation "L" => ↑(limit D)

/-- In the forward coefficient sequence the obstruction to lifting a
first cohomology class lies in the actual degree-two group modulo two. -/
theorem arithmeticCompactFirst_step_surjective (top : Subsingleton (arithmeticCompactLevel m d e 1 2))
    (n : ℕ) : Function.Surjective (arithmeticCompactStep m d e n 1) := by
  obtain ⟨i,z,_,h⟩ := compactCoefficient_shortExact (k := k) m d e (C) n
  let S := ShortComplex.mk i (compactIntegralSheafStep m d e (C) n) z
  have s := arithmeticPullback_shortExact π₀ _ (shortExact_underlyingAbelian S h)
  intro x
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₃ s x (n₁ := 2) rfl (top.elim _ 0)
  exact ⟨y,(arithmeticFirst_step_apply m d e n y).symm.trans hy⟩

/-- Every first cohomology class at any precision comes from the actual
integral inverse limit when the mod-two top obstruction vanishes. -/
theorem arithmeticCompactFirst_projection_surjective (top : Subsingleton (arithmeticCompactLevel m d e 1 2))
    (n : ℕ) : Function.Surjective (ev n) :=
  CohomologyTower.projection_surjective («V» := fun j ↦ V j) r
    (arithmeticCompactFirst_step_surjective m d e top) n

/-- Multiplying an integral class by two shifts the precision at which
its reduction vanishes by exactly one. -/
theorem arithmeticCompactFirst_double_projection (n : ℕ) (x : L) :
    (ev (n+1)) ((2:ℕ) • x) = 0 ↔ (ev n) x = 0 := by
  obtain ⟨u,inj,ur,_,_⟩ := arithmeticFirst_double_exact m d e n
  have h := (congrArg u (CohomologyTower.projection_step («V» := fun j ↦ V j) r x n).symm).trans
    (ur ((ev (n+1)) x))
  rw [map_nsmul]
  exact ⟨fun hx ↦ inj ((h.trans hx).trans u.map_zero.symm),fun hx ↦ h.symm.trans ((congrArg u hx).trans u.map_zero)⟩

/-- The kernel of the projection to precision n consists exactly of the
multiples of 2^n, without any top-degree vanishing hypothesis. -/
theorem arithmeticCompactFirst_projection_kernel (n : ℕ) (x : L) :
    (ev n) x = 0 ↔ ∃ y : L, (2^n : ℕ) • y = x := by
  constructor
  · induction n generalizing x with
    | zero => exact fun _ ↦ ⟨x,by rw [pow_zero,one_smul]⟩
    | succ n ih =>
      intro hx
      have first := CohomologyTower.projection_toFirst («V» := fun j ↦ V j) r x n
      have hx₁ : (ev 1) x = 0 := first.symm.trans ((congrArg (CohomologyTower.toFirst («V» := fun j ↦ V j) r n) hx).trans (map_zero _))
      obtain ⟨y,rfl⟩ := (arithmeticCompactFirst_reduction_kernel m d e x).mp hx₁
      obtain ⟨z,hz⟩ := ih y ((arithmeticCompactFirst_double_projection m d e n y).mp hx)
      exact ⟨z,by rw [pow_succ',mul_smul,hz]⟩
  · rintro ⟨y,rfl⟩
    rw [map_nsmul]
    exact arithmeticCompactLevel_pow_annihilates m d e n 1 _

/-- Reduction of the integral group-ring module modulo 2^n recovers
the original cohomology group at precision n. -/
def arithmeticCompactFirst_quotientEquiv (top : Subsingleton (arithmeticCompactLevel m d e 1 2)) (n : ℕ) :
    (L ⧸ LinearMap.range ((2^n : ℕ) • (LinearMap.id : L →ₗ[Λ] L))) ≃ₗ[Λ] (V n) := by
  let f := (ev n).hom
  have h : LinearMap.range ((2^n : ℕ) • (LinearMap.id : L →ₗ[Λ] L)) = LinearMap.ker f :=
    Submodule.ext fun x ↦ (arithmeticCompactFirst_projection_kernel m d e n x).symm
  exact (Submodule.quotEquivOfEq _ _ h).trans (f.quotKerEquivOfSurjective (arithmeticCompactFirst_projection_surjective m d e top n))

@[simp] theorem arithmeticCompactFirst_quotientEquiv_mk (top : Subsingleton (arithmeticCompactLevel m d e 1 2))
    (n : ℕ) (x : L) :
    arithmeticCompactFirst_quotientEquiv m d e top n (Submodule.Quotient.mk x) = (ev n) x := rfl

/-- The underlying 2-adic lattice before character specialization. -/
abbrev arithmeticCompactFirstLattice : ModuleCat.{0} ℤ_[2] :=
  (ModuleCat.restrictScalars (algebraMap ℤ_[2] Λ)).obj (limit D)

theorem arithmeticCompactFirstLattice_torsionFree : Module.IsTorsionFree ℤ_[2] (arithmeticCompactFirstLattice m d e) := by
  let M := arithmeticCompactFirstLattice m d e
  have double (x : M) (hx : (2:ℤ_[2]) • x = 0) : x = 0 := by
    have h : (2:ℕ) • (x : L) = 0 := (ofNat_smul_eq_nsmul ℤ_[2] 2 x).symm.trans hx
    apply Concrete.limit_ext D
    intro n
    have z : (ev (n.unop+1)) ((2:ℕ) • (x : L)) = 0 := (congrArg (ev (n.unop+1)) h).trans (map_zero _)
    exact ((arithmeticCompactFirst_double_projection m d e n.unop x).mp z).trans (map_zero _).symm
  have powers (n : ℕ) (x : M) (hx : (2:ℤ_[2])^n • x = 0) : x = 0 := by
    induction n with
    | zero => simpa only [pow_zero,one_smul] using hx
    | succ n ih =>
      rw [pow_succ',mul_smul] at hx
      exact ih (double _ hx)
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a x hx
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    apply powers a.valuation
    apply (PadicInt.unitCoeff ha).isUnit.smul_left_cancel.mp
    have fac : a = (PadicInt.unitCoeff ha : ℤ_[2]) * (2:ℤ_[2])^a.valuation := PadicInt.unitCoeff_spec ha
    rw [smul_zero,← mul_smul,← fac]
    exact hx

/-- The arithmetic first Tate lattice is finite free over the 2-adic
integers as soon as its precision-one group is finite. -/
theorem arithmeticCompactFirstLattice_finiteFree [Finite (V 1)] :
    Module.Finite ℤ_[2] (arithmeticCompactFirstLattice m d e) ∧ Module.Free ℤ_[2] (arithmeticCompactFirstLattice m d e) := by
  let (X : ModuleCat.{0} Λ) : Module ℤ_[2] X := Module.compHom X (algebraMap ℤ_[2] Λ)
  let (X : ModuleCat.{0} Λ) : IsScalarTower ℤ_[2] Λ X := IsScalarTower.of_compHom ℤ_[2] Λ X
  have : Module.Finite ℤ_[2] Λ := Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative k) ℤ_[2])
  have := arithmeticCompactFirstIntegral_finite m d e
  have finite : Module.Finite ℤ_[2] (arithmeticCompactFirstLattice m d e) :=
    Module.Finite.trans (R := ℤ_[2]) Λ L
  have := arithmeticCompactFirstLattice_torsionFree m d e
  exact ⟨finite,inferInstance⟩

end DimensionGrowth.FixedSquareEllipticOpen
