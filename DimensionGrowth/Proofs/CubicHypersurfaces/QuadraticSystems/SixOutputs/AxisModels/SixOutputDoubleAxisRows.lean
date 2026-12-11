/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisDeep
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputStandardRows

/-! The finite-field nonopposite table for the standard six outputs and
a binary residual with a double root at the marked base direction. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputDoubleAxis
open SixOutputMixedFrame
variable {k : Type} [Field k] [Fintype k]

/-- The actual critical sum is bounded by six times q⁷ everywhere and by
six times q⁶√q off the two explicitly parametrized parallel loci. -/
theorem criticalControl (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c d : k) (nc : c≠0)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (values x)+SixOutputBinaryAxis.residual 0 c d x)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    SixOutputPureAxis.criticalControl F e ψ (flatSupport (algebraMap k (Alg k) c) (algebraMap k (Alg k) d)) 6 := by
  intro h l V U py v
  dsimp only
  let p := (e h).2
  let f := (e h).1
  let m := tangentCovector e l
  let φ := algebraMap k (Alg k)
  let q := residueSize k
  let T := m 2/c
  let S := scalarTrace ψ c d (p 0) (p 2) (p 3) V U T (f 0) (f 3) (m 0) (m 3)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have root : 1≤Real.sqrt q := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have eq := critical_trace F e c d nc form ψ nt h l V U py v
  rw [eq,norm_mul,norm_pow,Complex.norm_natCast]
  constructor
  · have bound : ‖S‖≤2*q^2 := scalarTrace_uniform ψ c d (p 0) (p 2) (p 3) V U T (f 0) (f 3) (m 0) (m 3)
    change q^5*‖S‖≤6*q^7
    apply (mul_le_mul_of_nonneg_left bound (pow_nonneg qp.le 5)).trans
    nlinarith only [pow_nonneg qp.le 7,show q^5*(2*q^2)=2*q^7 by ring]
  · intro off
    have freq {t : k} (tv : T=V*t^2) : m 2=c*V*t^2 := by
      have h := (div_eq_iff nc).mp tv
      linear_combination h
    have moving (t : k) (w : p 3=t*p 0) (u : U=V*t) (tv : T=V*t^2) :
        shiftQuadratic c d (p 0) (p 2) t (f 0)+f 3*t≠0 := by
      intro flat
      apply off
      rw [v]
      exact moving_flat_extend φ c d p V U f m t py w u (freq tv) flat
    have stationary (hp : p 0=0) (hw : p 3=0) (nv : V≠0) (tv : T=V*(U/V)^2) : False := by
      apply off
      rw [v]
      exact stationary_flat_extend φ c d p V U f m (U/V) py hp hw (by field_simp) (freq tv)
    have bound : ‖S‖≤q*(Real.sqrt q+5) := scalarTrace_saving ψ nt odd c d (p 0) (p 2) (p 3) V U T
      (f 0) (f 3) (m 0) (m 3) moving stationary
    change q^5*‖S‖≤6*q^6*Real.sqrt q
    apply (mul_le_mul_of_nonneg_left bound (pow_nonneg qp.le 5)).trans
    nlinarith only [mul_nonneg (pow_nonneg qp.le 6) (sub_nonneg.mpr root),
      show q^5*(Real.sqrt q+5)*q = q^6*Real.sqrt q+5*q^6 by ring]

/-- Uniform rows on the original double-endpoint transform, including
the complete parallel locus and both deleted endpoints. -/
theorem split_rows :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10),F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (c d : k), c≠0 → (∀ a x,eval (e.symm (a,x)) F=dot a (values x)+SixOutputBinaryAxis.residual 0 c d x) →
      3<Fintype.card k → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
        rows (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | values (e y).2≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C := by
  obtain ⟨n,top⟩ := flatSupport_bounds
  obtain ⟨C,B,pos,all⟩ := SixOutputPureAxis.standard_rows_of_critical 6 (by norm_num) n
  refine ⟨C,B,pos,?_⟩
  intro k _ _ _ _ F hom e c d nc form size ψ nt odd p3
  let φ := algebraMap k (Alg k)
  obtain ⟨tc,td⟩ := top (Alg k) (φ c) (φ d)
  let Q : Poly k 4 := MvPolynomial.C c*X 2*X 3^2+MvPolynomial.C d*X 3^3
  have hQ : Q.IsHomogeneous 3 := (((isHomogeneous_X k 2).C_mul c).mul (isHomogeneous_X_pow 3 2)).add
    ((isHomogeneous_X_pow 3 3).C_mul d)
  apply all k F hom e Q hQ _ size ψ nt p3 _ tc td (criticalControl F e c d nc form ψ nt odd)
  intro a x
  simpa [Q,SixOutputBinaryAxis.residual] using form a x

end DimensionGrowth.SixOutputDoubleAxis
