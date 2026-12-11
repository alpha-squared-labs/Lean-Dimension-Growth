/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputStandardModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputBinaryAxisResonance
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputStandardModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputMixedAxisCoefficients

/-! The complementary exceptional lines for a simple zero of the binary
residual are quadratic Gauss sums, with the original endpoint deletion. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixOutputBinaryAxis
open SixOutputMixedFrame PureMixedLine
variable {k : Type} [Field k]

private def residualPoly (b c d : k) : Poly k 4 := C b*X 2^2*X 3+C c*X 2*X 3^2+C d*X 3^3

private theorem residualPoly_hom (b c d : k) : (residualPoly b c d).IsHomogeneous 3 :=
  ((((isHomogeneous_X_pow (R:=k) 2 2).C_mul b).mul (isHomogeneous_X k 3)).add
    (((isHomogeneous_X k 2).C_mul c).mul (isHomogeneous_X_pow 3 2))).add ((isHomogeneous_X_pow 3 3).C_mul d)

private def normal (b c d : k) : NormalForms k 4 6 :=
  { SixOutputPureAxis.model k with residual := residualPoly b c d, cubic := residualPoly_hom b c d }

private theorem residual_eval (b c d : k) (x : Vec k 4) : eval x (normal b c d).residual = residual b c d x := by
  simp [normal,residualPoly,residual]

private theorem normalForm {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4)) (b c d : k)
    (form : ∀ a x, eval (e.symm (a,x)) F = dot a (values x) + residual b c d x) :
    ∀ a x, eval (e.symm (a,x)) F = dot a ((normal b c d).mapValue x) + eval x (normal b c d).residual := by
  intro a x
  rw [form,residual_eval,show (normal b c d).mapValue x = values x from SixOutputPureAxis.modelValues x]

/-- The contribution with nonzero fourth barycentre coordinate saves
half a power over every finite field of characteristic greater than three. -/
theorem nondegenerate_bound [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 10)
    (hom : F.IsHomogeneous 3) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (b c d : k) (nb : b ≠ 0)
    (form : ∀ a x, eval (e.symm (a,x)) F = dot a (values x) + residual b c d x)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (p3 : ringChar k ≠ 3) (h l : Vec k 10) :
    ‖scalarPiece ψ F {y | values (e y).2 ≠ 0} (fun _ y s t ↦
      SixOutputPureAxis.keep (e h).2 (e y).2 s t ∧ ((e y).2+(t/(s+t)) • (e h).2) 3 ≠ 0) h l‖ ≤
      4*residueSize k^6*Real.sqrt (residueSize k) := by
  let M := normal b c d
  let T := LinearEquiv.refl k (Vec k 4)
  let u := SixOutputPureAxis.direction k
  let z := axis k
  let g := e.symm (0,z)
  have value (x : Vec k 4) : M.mapValue x = values x := SixOutputPureAxis.modelValues x
  have opt := normalForm F e b c d form
  have axisEq : (e g).2=T (baseLineCoordinates k u) := congrArg Prod.snd (e.apply_symm_apply _)
  have res (x : Vec k 4) : eval (T x) M.residual =
      dot ((0 : Vec k 4 →ₗ[k] Vec k 6) x) (values x)+dot (![0,0,b,c,d] : Vec k 5) (remainder x) := by
    simp [T,M,residual_eval,dot,Fin.sum_univ_succ,remainder,residual]
    ring
  have polar (v : Vec k 10) (_ : M.mapValue (e v).2 ≠ 0)
      (ray : binary (T.symm (e v).2) ∈ k ∙ u) (nz : (e v).2 3 ≠ 0) : v ⬝ᵥ gradientAt F g ≠ 0 := by
    have zero : (e v).2 1 = 0 := (SixOutputPureAxis.ray _).mp ray
    have flat (a : k) : M.mapValue ((e v).2+a • z) = M.mapValue (e v).2 := by
      rw [value,value]
      funext i
      fin_cases i <;> simp [values,z,axis,zero]
    have full := quadraticAxis_ambientPolar F hom e M opt z v flat
    have localPolar := axisPolar M T 0 (![0,0,b,c,d] : Vec k 5) res (e v).2 zero
    rw [full]
    have eq : (e v).2 ⬝ᵥ gradientAt M.residual z = b*(e v).2 3 := by simpa [T,z] using localPolar
    rw [eq]
    exact mul_ne_zero nb nz
  have bound := exceptional_quadratic_bound_on F hom e M T (SixOutputPureAxis.projection k) u u
    SixOutputPureAxis.presentation SixOutputPureAxis.kernel opt g axisEq (fun a ↦ a 3 ≠ 0)
    (fun a t ↦ by change (a 3+t*0 ≠ 0) ↔ _; simp) polar ψ nt odd p3 h l
  have keeps (p x : Vec k 4) (s t : k) : exceptional M T u p x s t ↔ SixOutputPureAxis.keep p x s t :=
    SixOutputPureAxis.sameKeep p x s t
  simpa only [value,keeps] using bound

end DimensionGrowth.SixOutputBinaryAxis
