/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightUnramifiedEigenvalue
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightScalarCharacterTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepCohomologyDecomposition
public import Mathlib.FieldTheory.SplittingField.Construction

/-! A single eigenvalue of a rational marked stalk normalizes a pure
coefficient block simultaneously at every embedding. The splitting field
is finite and the chosen complex embedding extends to it. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Matrix Polynomial
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [ConnectedSpace U.obj]
    {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : GeometricPoint U.obj) (p n : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^n)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {d r : ℕ} (b : Module.Basis (Fin d) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b ρ))
    (θ : E →+* ℂ) (s : closedPoints U.obj) (one : residueDegree f s.val = 1)
local notation "Γ" => EtaleFundamentalGroup U.obj x
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

include B card ct one in
/-- When the chosen rational stalk has radius one, twisting by a single
unramified character makes the system pointwise unitary at every embedding
over the given binary-adic embedding. Its original embedded power traces
are the new ones multiplied by powers of a complex unit. -/
theorem exists_markedBlockNormalization (rank : 0 < r)
    (pure : ∀ e : E →+* ℂ, (∀ c, e (algebraMap ℚ_[2] E c) = θ (algebraMap ℚ_[2] E c)) →
      ∃ R : ℝ, 0 < R ∧ ∀ y z, ((ρ (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = R^residueDegree f y.val)
    (unit : ∀ z, ((ρ (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ_[2] L) (l : ℕ) (b' : Module.Basis (Fin l) ℚ_[2] L)
      (σ : Γ →* GL (Fin r) L) (θ' : L →+* ℂ) (u : ℂ),
      Continuous (restrictScalarsRep b' σ) ∧ ‖u‖ = 1 ∧
      (∀ e : L →+* ℂ, (∀ c, e (algebraMap ℚ_[2] L c) = θ' (algebraMap ℚ_[2] L c)) →
        ∀ y z, ((σ (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = 1) ∧
      ∀ y : closedPoints U.obj, ∀ t : ℕ, θ (((ρ (Fr y)).val^t).trace) =
        u^(residueDegree f y.val*t) * θ' (((σ (Fr y)).val^t).trace) := by
  classical
  have : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis b
  let P := (ρ (Fr s)).val.charpoly
  let L := P.SplittingField
  have : FiniteDimensional ℚ_[2] L := Module.Finite.trans E L
  let b' := Module.finBasis ℚ_[2] L
  let : Algebra E ℂ := θ.toAlgebra
  let j := (IsAlgClosed.lift : L →ₐ[E] ℂ)
  let θ' := j.toRingHom
  let ρ' := (GeneralLinearGroup.map (algebraMap E L)).comp ρ
  have pol (y : closedPoints U.obj) :
      (ρ' (Fr y)).val.charpoly = (ρ (Fr y)).val.charpoly.map (algebraMap E L) :=
    Matrix.charpoly_map _ _
  have ct' := continuous_restrictScalarsRep_map B U x b b' ct
  obtain ⟨a,ha⟩ := (Polynomial.SplittingField.splits P).exists_eval_eq_zero (degree_ne_of_natDegree_ne (n:=0) (by
    simpa only [Polynomial.natDegree_map,P,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using rank.ne'))
  have eig : (ρ' (Fr s)).val.charpoly.IsRoot a := pol s ▸ ha
  obtain ⟨χ,hχ,_,val⟩ := unramifiedCharacter_of_matrixEigenvalue f x p n card b' ρ' ct' (Fr s) a eig
  let σ := inverseCharacterTwist χ ρ'
  have ctσ := continuous_inverseCharacterTwist χ ρ' b' hχ ct'
  have root (e : L →+* ℂ) : ((ρ (Fr s)).val.charpoly.map (e.comp (algebraMap E L))).IsRoot (e a) := by
    rw [←Polynomial.map_map,←pol]
    exact eig.map e
  have agree : θ'.comp (algebraMap E L) = θ := RingHom.ext j.commutes
  refine ⟨L,inferInstance,inferInstance,_,b',σ,θ',θ' a,ctσ,unit _ (agree ▸ root θ'),?_,?_⟩
  · intro e he y z hz
    let e₀ := e.comp (algebraMap E L)
    have compat (c : ℚ_[2]) : e₀ (algebraMap ℚ_[2] E c) = θ (algebraMap ℚ_[2] E c) := by
      change e (algebraMap E L (algebraMap ℚ_[2] E c)) = _
      rw [←IsScalarTower.algebraMap_apply,he,IsScalarTower.algebraMap_apply ℚ_[2] E L]
      exact RingHom.congr_fun agree _
    obtain ⟨R,pos,abs⟩ := pure e₀ compat
    have norm : ‖e a‖ = R := by simpa only [one,pow_one] using abs s _ (root e)
    apply inverseCharacterTwist_unitRoots χ ρ' e (Fr y) _ hz
    intro w hw
    rw [pol,Polynomial.map_map] at hw
    rw [val,map_pow,norm_pow,norm]
    exact abs y w hw
  · intro y t
    have h := congrArg θ' (inverseCharacterTwist_tracePower χ ρ' (Fr y) t)
    rw [val,←pow_mul,map_mul,map_pow] at h
    refine Eq.trans ?_ h
    change θ (((ρ (Fr y)).val^t).trace) = θ' ((((ρ (Fr y)).val.map (algebraMap E L))^t).trace)
    rw [←RingHom.mapMatrix_apply,←map_pow,RingHom.mapMatrix_apply,←AddMonoidHom.map_trace]
    exact (j.commutes _).symm

end DimensionGrowth
