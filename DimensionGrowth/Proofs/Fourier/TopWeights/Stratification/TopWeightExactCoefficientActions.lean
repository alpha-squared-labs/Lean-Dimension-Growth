/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightExactArithmeticRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterMonodromyMatrices
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsLinearEquiv

/-! Exact sequences before the choice of matrix coordinates. After restricting
scalars the continuous arithmetic companions of the two ends give one for
the original middle term over its original coefficient field. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
    {d : ℕ} (b : Module.Basis (Fin d) ℚ_[ℓ] E)
local instance (V : ModuleCat.{1} E) : Module ℚ_[ℓ] V := Module.compHom _ (algebraMap ℚ_[ℓ] E)
local instance (V : ModuleCat.{1} E) : IsScalarTower ℚ_[ℓ] E V := IsScalarTower.of_compHom _ _ _

private def coefficientActionCoordinates {r : ℕ} {V : ModuleCat.{1} E} (v : Module.Basis (Fin r) E V) :
    (Fin (r*d) → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] V :=
  (restrictScalarsEquiv b r).trans (v.equivFun.symm.restrictScalars ℚ_[ℓ])

private theorem coefficientActionCoordinates_mulVec {G : Type*} [Group G] {r : ℕ}
    (A : Action (ModuleCat.{1} E) G) (v : Module.Basis (Fin r) E A.V) (g : G) (w : Fin (r*d) → ℚ_[ℓ]) :
    coefficientActionCoordinates b v ((restrictScalarsRep b (monodromyMatrixRepresentation A v) g).val *ᵥ w) =
      (A.ρ g).asHom.hom (coefficientActionCoordinates b v w) := by
  change v.equivFun.symm (restrictScalarsEquiv b r (restrictScalarsMatrix b _ *ᵥ w)) = _
  rw [restrictScalarsEquiv_mulVec]
  apply v.equivFun.injective
  rw [v.equivFun.apply_symm_apply]
  let z := (coefficientActionCoordinates b v) w
  have eqn : v.equivFun z = restrictScalarsEquiv b r w := v.equivFun.apply_symm_apply _
  rw [←eqn]
  exact ((A.ρ g).asHom.hom).toMatrix_mulVec_repr v v z

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X) (ι : ℚ_[ℓ] →+* ℂ)
local notation "Γ" => EtaleFundamentalGroup X x
local notation "rep" A:arg v:arg => restrictScalarsRep b (monodromyMatrixRepresentation (A) (v))

/-- Two genuine equivariant arrows, exact in the middle, suffice for
realizability of the original representation after restriction of scalars.
The field bases and the bases of the three actions are arbitrary. -/
theorem exactCoefficientActions_realizable {A M C : Action (ModuleCat.{1} E) (Γ)} (a : A ⟶ M) (c : M ⟶ C)
    (seq : Function.Exact a.hom.hom c.hom.hom) {s t u : ℕ}
    (vA : Module.Basis (Fin s) E A.V) (vM : Module.Basis (Fin t) E M.V) (vC : Module.Basis (Fin u) E C.V)
    (cA : Continuous (rep A vA)) (cM : Continuous (rep M vM)) (cC : Continuous (rep C vC))
    (rA : IsIotaRealizable f x ι (rep A vA)) (rC : IsIotaRealizable f x ι (rep C vC)) :
    IsIotaRealizable f x ι (rep M vM) := by
  let coordinates {n : ℕ} {D : Action (ModuleCat.{1} E) (Γ)} (v : Module.Basis (Fin n) E D.V) :=
    coefficientActionCoordinates b v
  let entry {n m : ℕ} {D D' : Action (ModuleCat.{1} E) (Γ)} (h : D ⟶ D')
      (v : Module.Basis (Fin n) E D.V) (w : Module.Basis (Fin m) E D'.V) :=
    (((coordinates w).symm.toLinearMap.comp (h.hom.hom.restrictScalars ℚ_[ℓ])).comp
      (coordinates v).toLinearMap).toMatrix'
  have act {n m : ℕ} {D D' : Action (ModuleCat.{1} E) (Γ)} (h : D ⟶ D')
      (v : Module.Basis (Fin n) E D.V) (w : Module.Basis (Fin m) E D'.V) (z : Fin (n*d) → ℚ_[ℓ]) :
      coordinates w (entry h v w *ᵥ z) = h.hom.hom (coordinates v z) := by
    dsimp only [entry]
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    rfl
  have equivariance {n m : ℕ} {D D' : Action (ModuleCat.{1} E) (Γ)} (h : D ⟶ D')
      (v : Module.Basis (Fin n) E D.V) (w : Module.Basis (Fin m) E D'.V) (g : Γ) :
      entry h v w * ((rep D v) g).val = ((rep D' w) g).val * entry h v w := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro z
    apply (coordinates w).injective
    simp only [Matrix.mulVecLin_apply,←Matrix.mulVec_mulVec]
    rw [act,coefficientActionCoordinates_mulVec,coefficientActionCoordinates_mulVec,act]
    exact ConcreteCategory.congr_hom (h.comm g) _
  apply arithmeticRealizable_of_exact f x ι _ cA _ cM _ cC _ _ (equivariance a vA vM)
    (equivariance c vM vC) _ rA rC
  intro z
  constructor
  · intro hz
    have hc : c.hom.hom (coordinates vM z) = 0 := by rw [←act, hz, map_zero]
    obtain ⟨y,hy⟩ := (seq _).mp hc
    refine ⟨(coordinates vA).symm y,(coordinates vM).injective ?_⟩
    rw [act,LinearEquiv.apply_symm_apply,hy]
  · rintro ⟨y,rfl⟩
    apply (coordinates vC).injective
    rw [act,act,map_zero]
    exact (seq _).mpr ⟨coordinates vA y,rfl⟩

end DimensionGrowth.Deligne
