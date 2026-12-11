/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticTorsion
public import TauCeti.RingTheory.Smooth.IntegralClosure

/-! Descent of operations on the finite étale torsion covers. A map from
a finite cover to another is determined by its generic fibre. Over the
normal discriminant open every such generic algebra map extends uniquely. -/

public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.EllipticHalving

variable {R F B C : Type} [CommRing R] [CommRing F] [Algebra R F] [IsIntegrallyClosedIn R F]
  [CommRing B] [CommRing C] [Algebra R B] [Algebra R C] [Algebra.IsIntegral R B] [Algebra.Smooth R C]

/-- An algebra homomorphism on the generic fibres extends uniquely when
the source algebra is integral and the target algebra is smooth. This
allows disconnected finite étale algebras in either argument. -/
theorem genericHom_bijective :
    Function.Bijective (fun h : B →ₐ[R] C ↦
      (Algebra.TensorProduct.map (AlgHom.id F F) h : F ⊗[R] B →ₐ[F] F ⊗[R] C)) := by
  let j : C →ₐ[R] F ⊗[R] C := Algebra.TensorProduct.includeRight
  have inj : Function.Injective j := Algebra.TensorProduct.includeRight_injective
    (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn R F)).1
  constructor
  · intro f g eq
    apply AlgHom.ext
    intro b
    apply inj
    exact congrArg (fun h : F ⊗[R] B →ₐ[F] F ⊗[R] C ↦ h (1 ⊗ₜ[R] b)) eq
  · intro g
    let k : B →ₐ[R] F ⊗[R] C := (g.restrictScalars R).comp Algebra.TensorProduct.includeRight
    have inRange (b : B) : k b ∈ j.range :=
      ((Algebra.IsIntegral.isIntegral (R := R) b).map k).exists_includeRight_eq
    let e := AlgEquiv.ofInjective j inj
    let h := e.symm.toAlgHom.comp (k.codRestrict j.range inRange)
    have agree (b : B) : j (h b) = k b :=
      congrArg Subtype.val (e.apply_symm_apply ((k.codRestrict j.range inRange) b))
    refine ⟨h, Algebra.TensorProduct.ext_ring (AlgHom.ext fun b ↦ ?_)⟩
    exact agree b

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticQuadraticPointCount (curve)
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "A" => Ring m d e
local notation "W" => equation m d e
local notation "T" => EllipticHalving.tower (WeierstrassCurve.a₂ W) (WeierstrassCurve.a₄ W)
  (WeierstrassCurve.a₆ W) (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e)

/-- In particular, a generic algebra map from one of the explicit
primitive coordinate algebras to another extends uniquely over every
smooth parameter of this pencil. -/
theorem torsionChart_genericHom (n r : ℕ) :
    let F := FractionRing A
    Function.Bijective (fun h : (T n).Carrier →ₐ[A] (T r).Carrier ↦
      (Algebra.TensorProduct.map (AlgHom.id F F) h :
        F ⊗[A] (T n).Carrier →ₐ[F] F ⊗[A] (T r).Carrier)) := by
  let : Module.Finite A (T n).Carrier := Module.Finite.of_basis (T n).basis.some
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A
    (Submonoid.powers (fixedSquareDiscriminant m d e))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (discriminant_ne_zero m d e))
  exact EllipticHalving.genericHom_bijective

end DimensionGrowth.FixedSquareEllipticOpen
