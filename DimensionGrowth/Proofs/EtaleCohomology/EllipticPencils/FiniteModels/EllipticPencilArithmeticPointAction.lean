/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilClosedGermSum

/-! Smooth rational points of the geometric parameter open and their action
under constant-field automorphisms. Both the projection to the arithmetic
pencil and the direction of the action are equalities of scheme maps. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier

variable {k : Type} [Field k] (m d e t : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "D" => fixedSquareDiscriminant m d e
local notation "Dg" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "W" => QuarticDoubleCover.curve (fixedSquareDoubleCover m d e t)

theorem geometricEval_isUnit (smooth : (W).IsElliptic) :
    IsUnit (evalRingHom (inc t) Dg) := by
  change IsUnit ((Dg).eval (inc t))
  rw [← geometricDiscriminant m d e, Polynomial.eval_map_apply]
  exact (isUnit_iff_ne_zero.mpr ((fixedSquareDiscriminant_open m d e t).mp smooth)).map inc

/-- The geometric point over a smooth original-field parameter, evaluated
as a morphism from the spectrum of the algebraic closure. -/
def rationalGeometricLift (smooth : (W).IsElliptic) : Spec (.of κ) ⟶ parameterOpen Dg :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift Dg (geometricEval_isUnit m d e t smooth)))

private theorem rationalGeometricLift_chart (smooth : (W).IsElliptic) :
    rationalGeometricLift m d e t smooth ≫ parameterInclusion Dg =
      Spec.map (CommRingCat.ofHom (evalRingHom (inc t))) := by
  rw [rationalGeometricLift, parameterInclusion, ← Spec.map_comp]
  exact congrArg (fun h : κ[X] →+* κ ↦ Spec.map (CommRingCat.ofHom h))
    (IsLocalization.Away.lift_comp Dg (geometricEval_isUnit m d e t smooth))

/-- A constant automorphism on the geometric open agrees at this point
with its spectrum map on the source. -/
theorem rationalGeometricLift_constant (smooth : (W).IsElliptic) (σ : κ ≃ₐ[k] κ) :
    rationalGeometricLift m d e t smooth ≫ (pencilOpenConstantIso m d e σ).hom =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ rationalGeometricLift m d e t smooth := by
  apply (cancel_mono (parameterInclusion Dg)).mp
  change (_ ≫ openFieldMap σ.toRingHom (geometricDiscriminant_invariant m d e σ)) ≫ _ = _
  rw [Category.assoc, openFieldMap_inclusion, ← Category.assoc, rationalGeometricLift_chart,
    Category.assoc, rationalGeometricLift_chart]
  unfold affineFieldMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    simp
  · simp [σ.commutes t]

/-- Projection gives the geometric point used for the arithmetic
stalk of the original finite torsion sheaf. -/
theorem rationalGeometricLift_projection (smooth : (W).IsElliptic)
    (f : FixedSquareEllipticOpen.Ring m d e →+* k)
    (over : f.comp (algebraMap k[X] (FixedSquareEllipticOpen.Ring m d e)) =
      eval₂RingHom (algebraMap k k) t) :
    rationalGeometricLift m d e t smooth ≫ pencilOpenProjection m d e =
      Spec.map (CommRingCat.ofHom ((inc).comp f)) := by
  apply (cancel_mono (parameterInclusion D)).mp
  rw [Category.assoc, openFieldMap_inclusion, ← Category.assoc, rationalGeometricLift_chart]
  unfold affineFieldMap parameterInclusion
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (evalRingHom (inc t)).comp (Polynomial.mapRingHom inc) =
    ((inc).comp f).comp (algebraMap k[X] (FixedSquareEllipticOpen.Ring m d e))
  rw [RingHom.comp_assoc, over]
  apply Polynomial.ringHom_ext
  · intro a
    simp
  · simp

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (smooth : (fixedSquareDoubleCover m d e t).curve.IsElliptic) (f : FixedSquareEllipticOpen.Ring m d e →+* k)
  (over : f.comp (algebraMap k[X] (FixedSquareEllipticOpen.Ring m d e)) = eval₂RingHom (algebraMap k k) t)
local notation "s₀" => rationalGeometricLift m d e t smooth
local notation "p₀" => Spec.map (CommRingCat.ofHom ((inc).comp f))
local notation "Φ" => Scheme.pointSmallEtale s₀
local notation "π₀" => pencilOpenProjection m d e
local notation "proj₀" => rationalGeometricLift_projection m d e t smooth f over
local notation "Jg" => (parameterOpen Dg).smallEtaleTopology
local notation "J" => (parameterOpen D).smallEtaleTopology
local notation "Ψ" => AffineEtaleStalk.geometricPoint (Ω := κ) f
variable {A : Type*} [Category* A] [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A]
    [HasWeakSheafify (parameterOpen (fixedSquareDiscriminant (algebraMap k (Alg k) m) (algebraMap k (Alg k) d)
      (algebraMap k (Alg k) e))).smallEtaleTopology A]

abbrev rationalGeometricStalkFunctor (A : Type*) [Category* A] [HasLimitsOfSize.{0,0} A]
    [HasColimitsOfSize.{0,0} A] [HasWeakSheafify (parameterOpen Dg).smallEtaleTopology A] :=
  arithmeticPullback π₀ A ⋙ (Φ).sheafFiber

abbrev rationalGeometricStalkIso (G : Sheaf J A) :
    (rationalGeometricStalkFunctor m d e t smooth A).obj G ≅ (Ψ).sheafFiber.obj G :=
  (arithmeticPointStalkIso (A := A) s₀ π₀ p₀ proj₀).app G

abbrev rationalDeckAction (σ : κ ≃ₐ[k] κ) (G : Sheaf J A) :=
  descendedDeckStalk (pencilOpenConstantIso m d e σ) s₀ (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (rationalGeometricLift_constant m d e t smooth σ) π₀ (pencilOpenConstantIso_projection m d e σ) G

/-- On the genuine geometric inverse-image sheaf the action at a rational
point agrees, through the geometric stalk comparison, with the original
Galois point map for the very same coefficient automorphism. -/
theorem rationalDeckAction_arithmetic (σ : κ ≃ₐ[k] κ) (G : Sheaf J A) :
    (rationalGeometricStalkIso m d e t smooth f over G).inv ≫ rationalDeckAction m d e t smooth σ G =
      (AffineEtaleStalk.pointMap f σ).sheafFiber.app G ≫ (rationalGeometricStalkIso m d e t smooth f over G).inv :=
  descendedDeckStalk_arithmetic (pencilOpenConstantIso m d e σ) s₀ (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (rationalGeometricLift_constant m d e t smooth σ) π₀ (pencilOpenConstantIso_projection m d e σ) p₀ proj₀
    (AffineEtaleStalk.pointMap f σ) (fun _ _ ↦ rfl) G

variable [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
local notation "T" n => torsionTwistedDual m d e n k
local notation "Fr" => geometricConstantFrobenius k
local notation "Ab" => AddCommGrpCat.{0}
local notation "pbAb" => rationalGeometricStalkFunctor m d e t smooth Ab
local notation "step" n => underlyingCoefficientMap (reduce k (Nat.le_succ n)) (torsionTwistedDualReduction k m d e n)

include f over in
/-- The geometric-point descent operator commutes with the actual map
of inverse-image stalks induced by finite coefficient reduction. -/
theorem rationalDeckAction_transition (n : ℕ) :
    (pbAb).map (step n) ≫ rationalDeckAction m d e t smooth Fr (underlyingAbelian (T n)) =
      rationalDeckAction m d e t smooth Fr (underlyingAbelian (T (n+1))) ≫ (pbAb).map (step n) :=
  descendedDeckStalk_natural (pencilOpenConstantIso m d e Fr) s₀ (Spec.map (CommRingCat.ofHom (Fr).toRingHom))
    (rationalGeometricLift_constant m d e t smooth Fr) π₀ (pencilOpenConstantIso_projection m d e Fr) p₀ proj₀
    (AffineEtaleStalk.pointMap f Fr) (fun _ _ ↦ rfl) (step n)

variable {z : Alg k} (root : z ^ Fintype.card k - z = algebraMap k (Alg k) t)
local notation "basis" => evaluationCompatibleBases (Ω := κ) m d e t f over
local notation "M" => coherentDualGerms m d e t f over root basis
local notation "ev" n => (rationalGeometricStalkIso m d e t smooth f over (T n)).inv
local notation "opFr" n => rationalDeckAction m d e t smooth Fr (T n)

theorem rationalCoherentDeckAction_level (v : M) (n : ℕ) :
    (opFr n) ((ev n) (v.val n)) =
      (ev n) ((coherentDualGermAction m d e t f over root basis Fr v).val n) :=
  (ConcreteCategory.congr_hom (rationalDeckAction_arithmetic m d e t smooth f over Fr (T n)) (v.val n)).trans
    (congrArg (ev n) (coherentDualGermAction_level m d e t f over root basis Fr v n).symm)

/-- Existence and uniqueness of the integral operator defined by the
actual descent action on the geometric inverse-image stalk at every
precision, before choosing a character or an embedding. -/
theorem rationalGeometricFrobenius_unique :
    ∃! F : Module.End (Integral k) M, ∀ v n, (ev n) ((F v).val n) = (opFr n) ((ev n) (v.val n)) := by
  let F := coherentDualGermAction m d e t f over root basis Fr
  have value (v : M) (n : ℕ) : (ev n) ((F v).val n) = (opFr n) ((ev n) (v.val n)) :=
    (rationalCoherentDeckAction_level m d e t smooth f over root v n).symm
  refine ⟨F, value, fun G hG ↦ LinearMap.ext fun v ↦ Subtype.ext (funext fun n ↦ ?_)⟩
  exact (rationalGeometricStalkIso m d e t smooth f over (T n)).symm.toLinearEquiv.injective
    ((hG v n).trans (value v n).symm)

def rationalGeometricFrobenius : Module.End (Integral k) M :=
  (rationalGeometricFrobenius_unique m d e t smooth f over root).choose

theorem rationalGeometricFrobenius_eq :
    rationalGeometricFrobenius m d e t smooth f over root = coherentDualGermAction m d e t f over root basis Fr :=
  ((rationalGeometricFrobenius_unique m d e t smooth f over root).choose_spec.2 _
    (fun v n ↦ (rationalCoherentDeckAction_level m d e t smooth f over root v n).symm)).symm

/-- Trace and weight of the operator characterized by finite geometric
descent, specialized at the prescribed original-field character. -/
theorem rationalGeometricFrobenius_traceAndWeight (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) :
    letI := (specialize k ι ψ).toAlgebra
    let F := (rationalGeometricFrobenius m d e t smooth f over root).baseChange Coeff
    ι (LinearMap.trace Coeff _ F) = ψ t * ((W).frobeniusTrace : ℂ) ∧
      ∀ μ, Module.End.HasEigenvalue F μ → TauCeti.IsIotaPure ι (Fintype.card k) 1 μ := by
  let := (specialize k ι ψ).toAlgebra
  rw [rationalGeometricFrobenius_eq]
  have h := specializedDualGerm_closedTraceAndWeight m d e t f over root basis ι ψ odd
  have eqF : specializedDualGermAction m d e t f over root basis ι ψ (arithmeticFrobenius k κ)⁻¹ =
      (coherentDualGermAction m d e t f over root basis Fr).baseChange Coeff := rfl
  refine ⟨?_,fun μ hμ ↦ h.2 μ (eqF.symm ▸ hμ)⟩
  calc
    _ = ι (LinearMap.trace Coeff _ (specializedDualGermAction m d e t f over root basis ι ψ
      (arithmeticFrobenius k κ)⁻¹)) := congrArg (fun u ↦ ι (LinearMap.trace Coeff _ u)) eqF.symm
    _ = _ := h.1.trans (by simp only [Algebra.algebraMap_self_apply, Algebra.trace_self_apply])

/-- The local coefficient on the arithmetic pullback, defined only from
the levelwise action of the geometric deck transformation. -/
def rationalDeckTrace (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (x : fieldPoints m d e k) : ℂ := by
  let j : FixedSquareEllipticOpen.Ring m d e →ₐ[k] k := Spec.homEquivAlgHom x
  let t' := j (parameter m d e)
  let ov := parameterEvaluation m d e k j
  have good : (fixedSquareDoubleCover m d e t').curve.IsElliptic := by
    simpa only [Algebra.algebraMap_self_apply] using (factors_iff m d e (algebraMap k k) t').mp ⟨j.toRingHom,ov⟩
  let r := exists_root k κ (inc t')
  letI := (specialize k ι ψ).toAlgebra
  exact ι (LinearMap.trace Coeff _ ((rationalGeometricFrobenius m d e t' good j.toRingHom ov r.choose_spec).baseChange Coeff))

theorem rationalDeckTrace_eq (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (x : fieldPoints m d e k) :
    rationalDeckTrace m d e ι ψ x = fieldPointDualGermTrace m d e k ι ψ x := by
  let := (specialize k ι ψ).toAlgebra
  let j : FixedSquareEllipticOpen.Ring m d e →ₐ[k] k := Spec.homEquivAlgHom x
  let t' := j (parameter m d e)
  let ov := parameterEvaluation m d e k j
  have good : (fixedSquareDoubleCover m d e t').curve.IsElliptic := by
    simpa only [Algebra.algebraMap_self_apply] using (factors_iff m d e (algebraMap k k) t').mp ⟨j.toRingHom,ov⟩
  let r := exists_root k κ (inc t')
  exact congrArg (fun u ↦ ι (LinearMap.trace Coeff _ (u.baseChange Coeff)))
    (rationalGeometricFrobenius_eq m d e t' good j.toRingHom ov r.choose_spec)

/-- The actual local coefficients of the descended sheaf sum to the
Fourier coefficient of the pencil, with geometric Frobenius orientation. -/
theorem rationalDeckTrace_sum (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) :
    letI := Fintype.ofFinite (fieldPoints m d e k)
    (∑ x : fieldPoints m d e k, rationalDeckTrace m d e ι ψ x) =
      ∑ z : k with (fixedSquareDoubleCover m d e z).curve.IsElliptic,
        ψ z * ((fixedSquareDoubleCover m d e z).curve.frobeniusTrace : ℂ) := by
  let := Fintype.ofFinite (fieldPoints m d e k)
  exact (Finset.sum_congr rfl (fun x _ ↦ rationalDeckTrace_eq m d e ι ψ x)).trans (by
    simpa only [Algebra.algebraMap_self_apply, Algebra.trace_self_apply] using fieldPointDualGerm_traceSum m d e k ι ψ odd)

end DimensionGrowth.FixedSquareEllipticOpen
