/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualStalk

/-! Coherent families of geometric germs of the actual finite twisted
dual. Their components are compared on doubling in the same elliptic
curve. Extending the resulting integral module along the prescribed
additive character gives the cohomological Frobenius at smooth points. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial WeierstrassCurve
open scoped Classical TensorProduct WeierstrassCurve
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients

variable {k K F Ω : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  [Field Ω] [Algebra F Ω] [IsSepClosed Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  (m d e : K) (t : F) (f : FixedSquareEllipticOpen.Ring m d e →+* F)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom (algebraMap K F) t)
  {z : Ω} (root : z ^ Fintype.card k - z = algebraMap F Ω t)
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (algebraMap K F m)
  (algebraMap K F d) (algebraMap K F e) t)
local notation "P" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (V⁄Ω))
local notation "D" n => torsionTwistedDual m d e n k
local notation "C" n => torsionTwistedDualStalk m d e n t f over root

/-- The geometric module at one precision, viewed over the integral
group ring through coefficient reduction. -/
abbrev integralGermLevel (n : ℕ) :=
  (ModuleCat.restrictScalars.{0} (modPow k n)).obj (((Φ).sheafFiber (A := ModuleCat (Level k n))).obj (D n))

include over in
/-- The smooth localization supplies compatible bases at each evaluation, so
the choice of such bases in the comparisons below imposes no condition. -/
def evaluationCompatibleBases : CompatibleTateBases P := by
  have : NeZero (2:Ω) := by
    let j := (algebraMap F Ω).comp (algebraMap K F)
    exact ⟨fun h ↦ NeZero.ne (2:K) (j.injective (by simpa only [map_ofNat,map_zero] using h))⟩
  have : (V).IsElliptic := (factors_iff m d e _ _).mp ⟨f,over⟩
  exact (baseChange_compatibleBases (E := Ω) V ⟨rfl,rfl⟩).some

variable (b : CompatibleTateBases (((QuarticDoubleCover.curve (fixedSquareDoubleCover
  (algebraMap K F m) (algebraMap K F d) (algebraMap K F e) t))⁄Ω).toAffine.Point))

/-- Realization of an integral functional as an actual germ at each level. -/
def integralFunctionalGerm (n : ℕ) :
    IntegralTateFunctional k P →ₗ[Integral k] integralGermLevel (k := k) (Ω := Ω) m d e f n where
  toFun ℓ := (C n).symm (reduceTateFunctional b ℓ n)
  map_add' ℓ u := by
    apply (C n).injective
    change (C n) ((C n).symm _) = (C n) ((C n).symm _ + (C n).symm _)
    rw [map_add, (C n).apply_symm_apply, (C n).apply_symm_apply, (C n).apply_symm_apply]
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := evaluateLevel_onto b n y
    simp only [LinearMap.add_apply, reduceTateFunctional_evaluate, map_add]
  map_smul' a ℓ := by
    apply (C n).injective
    change (C n) ((C n).symm _) = (C n) (modPow k n a • (C n).symm _)
    rw [map_smul, (C n).apply_symm_apply, (C n).apply_symm_apply]
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := evaluateLevel_onto b n y
    simp only [LinearMap.smul_apply, reduceTateFunctional_evaluate, smul_eq_mul, map_mul]

theorem integralFunctionalGerm_value (n : ℕ) (ℓ : IntegralTateFunctional k P) :
    (C n) (integralFunctionalGerm m d e t f over root b n ℓ) = reduceTateFunctional b ℓ n :=
  (C n).apply_symm_apply _

local notation "G" => integralFunctionalGerm m d e t f over root b
local notation "A" => IntegralTateFunctional k P

/-- This submodule of the product consists exactly of families compatible
on doubling and simultaneous coefficient reduction. -/
def coherentDualGerms := LinearMap.range (LinearMap.pi G)

theorem mem_coherentDualGerms (s : ∀ n, integralGermLevel (k := k) (Ω := Ω) m d e f n) :
    s ∈ coherentDualGerms m d e t f over root b ↔ ∀ n x,
      reduce k n.le_succ ((C (n+1)) (s (n+1)) x) = (C n) (s n) (doubleAdd P n x) := by
  constructor
  · rintro ⟨ℓ,rfl⟩ n x
    change reduce k n.le_succ ((C (n+1)) (G (n+1) ℓ) x) = (C n) (G n ℓ) _
    rw [integralFunctionalGerm_value, integralFunctionalGerm_value]
    exact (reduceTateDual b ℓ).property n x
  · intro h
    let w : CompatibleFiniteDual k P := ⟨fun n ↦ (C n) (s n),h⟩
    obtain ⟨ℓ,eq⟩ := (reduceTateDual_bijective (k := k) b).surjective w
    refine ⟨ℓ,funext fun n ↦ (C n).injective ?_⟩
    exact (integralFunctionalGerm_value m d e t f over root b n ℓ).trans
      (congrArg (fun v : CompatibleFiniteDual k P ↦ v.val n) eq)

/-- Every coherent geometric family arises from a unique integral
functional. No commutation of an étale stalk with an infinite limit is used. -/
def integralGermEquiv : A ≃ₗ[Integral k] coherentDualGerms m d e t f over root b :=
  LinearEquiv.ofInjective (LinearMap.pi G) (by
    intro ℓ u eq
    apply (reduceTateDual_bijective (k := k) b).injective
    apply Subtype.ext
    funext n
    exact (integralFunctionalGerm_value m d e t f over root b n ℓ).symm.trans
      ((congrArg (C n) (congrFun eq n)).trans (integralFunctionalGerm_value m d e t f over root b n u)))

local notation "I" => integralGermEquiv m d e t f over root b
local notation "M" => coherentDualGerms m d e t f over root b

def integralTwistedOperator (g : Ω ≃ₐ[F] Ω) : Module.End (Integral k) A where
  toFun := integralTwistedAction V root g
  map_add' _ _ := LinearMap.ext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := LinearMap.ext fun _ ↦ mul_left_comm _ _ _

/-- The action on the integral module of coherent germs. -/
def coherentDualGermAction (g : Ω ≃ₐ[F] Ω) : Module.End (Integral k) M :=
  (I).conj (integralTwistedOperator m d e t root g)

/-- On every coordinate it acts by the endomorphism of the actual site
point applied to the actual internal Hom sheaf. -/
theorem coherentDualGermAction_level (g : Ω ≃ₐ[F] Ω) (x : M) (n : ℕ) :
    (coherentDualGermAction m d e t f over root b g x).val n =
      (AffineEtaleStalk.pointMap f g).sheafFiber.app (D n) (x.val n) := by
  obtain ⟨ℓ,rfl⟩ := (I).surjective x
  apply (C n).injective
  change (C n) (G n (integralTwistedAction V root g ((I).symm ((I) ℓ)))) =
    (C n) ((AffineEtaleStalk.pointMap f g).sheafFiber.app (D n) (G n ℓ))
  rw [(I).symm_apply_apply]
  exact (integralFunctionalGerm_value m d e t f over root b n _).trans
    ((reduceTateFunctional_galois V root b ℓ g n).trans
      ((congrArg (finiteTwistedAction V root g n) (integralFunctionalGerm_value m d e t f over root b n ℓ).symm).trans
        (torsionTwistedDualStalk_galois m d e n t f over root g (G n ℓ)).symm))

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "sp" => specialize k ι ψ
local notation "V₂" => Module.Dual Coeff (Coeff ⊗[ℤ_[2]] twoAdicTate P)
local notation "ρ" => Representation.dual (extendIntegral (pointTateAction (E := Ω) V))
local notation "χ" => character (twoAdicLift ι ψ) root

/-- Specializing the module of coherent geometric germs realizes the full
character-twisted elliptic dual. -/
def specializedDualGermEquiv :
    letI := (sp).toAlgebra
    Coeff ⊗[Integral k] M ≃ₗ[Coeff] V₂ :=
  letI := (sp).toAlgebra
  ((I).symm.baseChange (Integral k) Coeff _ _).trans (specializeTateEquiv V ι ψ b)

local notation "E" => specializedDualGermEquiv m d e t f over root b ι ψ

theorem specializedDualGermEquiv_tmul (a : Coeff) (x : M) :
    letI := (sp).toAlgebra
    (E) (a ⊗ₜ[Integral k] x) = a • specializeTateFunctional V ι ψ ((I).symm x) :=
  letI := (sp).toAlgebra
  specializeTateEquiv_tmul V ι ψ b a ((I).symm x)

def specializedDualGermAction (g : Ω ≃ₐ[F] Ω) :
    letI := (sp).toAlgebra
    Module.End Coeff (Coeff ⊗[Integral k] M) :=
  letI := (sp).toAlgebra
  (coherentDualGermAction m d e t f over root b g).baseChange Coeff

local notation "σ" => specializedDualGermAction m d e t f over root b ι ψ

/-- The coordinatewise site action, after the specified specialization,
intertwines the original inverse-translation twist. -/
theorem specializedDualGermEquiv_galois (g : Ω ≃ₐ[F] Ω) :
    letI := (sp).toAlgebra
    ∀ x, (E) (σ g x) = coefficientTwist ρ χ g ((E) x) := by
  let := (sp).toAlgebra
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a x =>
    change (E) ((coherentDualGermAction m d e t f over root b g).baseChange Coeff (a ⊗ₜ[Integral k] x)) = _
    rw [LinearMap.baseChange_tmul, specializedDualGermEquiv_tmul, specializedDualGermEquiv_tmul, map_smul]
    apply congrArg (a • ·)
    change specializeTateFunctional V ι ψ ((I).symm ((I) (integralTwistedAction V root g ((I).symm x)))) = _
    rw [(I).symm_apply_apply, specializeTateFunctional_galois]

/-- The representation with the coordinatewise action of the geometric
site points on the actual finite sheaf germs. -/
def specializedDualGermRepresentation :
    letI := (sp).toAlgebra
    Representation Coeff (Gal(Ω/F)) (Coeff ⊗[Integral k] M) := by
  let := (sp).toAlgebra
  let τ := coefficientTwist ρ χ
  have h := specializedDualGermEquiv_galois m d e t f over root b ι ψ
  refine { toFun := σ, map_one' := ?_, map_mul' := ?_ }
  · apply LinearMap.ext
    intro v
    apply (E).injective
    exact (h 1 v).trans (congrArg (fun a : Module.End Coeff V₂ ↦ a ((E) v)) (map_one τ))
  · intro g g'
    apply LinearMap.ext
    intro v
    apply (E).injective
    change (E) (σ (g*g') v) = (E) (σ g (σ g' v))
    rw [h g, h g', h (g*g')]
    exact congrArg (fun a : Module.End Coeff V₂ ↦ a ((E) v)) (map_mul τ g g')

def specializedDualGermRepresentationEquiv :
    letI := (sp).toAlgebra
    (specializedDualGermRepresentation m d e t f over root b ι ψ).Equiv (coefficientTwist ρ χ) :=
  letI := (sp).toAlgebra
  .mk (E) (fun g ↦ LinearMap.ext (specializedDualGermEquiv_galois m d e t f over root b ι ψ g))

/-- At every closed-field evaluation the action on the scalar extension
of the coherent germs of the sheaves has exactly the trace of the pencil
summand and is pure of weight one. -/
theorem specializedDualGerm_closedTraceAndWeight [Fintype F] [Algebra.IsAlgebraic F Ω]
    (odd : ringChar F ≠ 2) :
    letI := (sp).toAlgebra
    let Fr := σ (arithmeticFrobenius F Ω)⁻¹
    ι (LinearMap.trace Coeff _ Fr) = ψ (Algebra.trace k F t) * ((V).frobeniusTrace : ℂ) ∧
      ∀ μ, Module.End.HasEigenvalue Fr μ → TauCeti.IsIotaPure ι (Fintype.card F) 1 μ := by
  let := (sp).toAlgebra
  intro Fr
  have : (V).IsElliptic := (factors_iff m d e _ _).mp ⟨f,over⟩
  let τ := coefficientTwist ρ χ (arithmeticFrobenius F Ω)⁻¹
  have nat (x) : (E) (Fr x) = τ ((E) x) := specializedDualGermEquiv_galois m d e t f over root b ι ψ _ x
  have conj : (E).conj Fr = τ := LinearMap.ext fun y ↦
    (nat ((E).symm y)).trans (congrArg τ ((E).apply_symm_apply y))
  refine ⟨?_,fun μ hm ↦ ?_⟩
  · rw [← LinearMap.trace_conj' Fr (E),conj]
    exact twisted_fibreTrace V ⟨rfl,rfl⟩ odd ι ψ root
  · obtain ⟨x,hx,nz⟩ := hm.exists_hasEigenvector
    apply twisted_fibre_pure V ⟨rfl,rfl⟩ odd ι ψ root μ
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (E) x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun h ↦ nz ((E).injective (h.trans (E).map_zero.symm))⟩
    rw [← nat, Module.End.mem_eigenspace_iff.mp hx, map_smul]

end DimensionGrowth.FixedSquareEllipticOpen
