/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubeResidualSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubeResidualCollinear
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisRows

/-! Complete nonopposite scalar rows for the split six-output model
with residual equal to any multiple of the last coordinate cubed. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputCube
open SixOutputPureAxis SixOutputMixedFrame
variable {k : Type} [Field k] [Fintype k]

theorem cubeControl (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (g : k) (ng : g≠0)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (values x)+g*(x 3)^3)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3) :
    criticalControl F e ψ (cubeSupport (algebraMap k (Alg k) g)) 10 := by
  intro h l V U py v
  let p := (e h).2
  let d := (e h).1
  let m := tangentCovector e l
  let P := p 0
  let W := p 3
  let q := residueSize k
  let f := exponent g P W (d 0) (d 3) (m 0) (m 3)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have root := Real.one_le_sqrt.mpr one
  let z := joined p V U d m
  have read : Fin.append (Fin.append (e h).2 (normalCovector e l)) (Fin.append (e h).1 (tangentCovector e l))=z := by rw [v];rfl
  dsimp only
  rw [terminal_coordinate_trace F e (fun w ↦ g*w^3) form ψ nt h l V U py v,read]
  by_cases hz : m 2=0
  swap
  · rw [ite_eq_right hz,norm_zero]
    exact ⟨by positivity,fun _ ↦ by positivity⟩
  rw [ite_eq_left hz,norm_mul,norm_pow,Complex.norm_natCast]
  change q^5*‖sumOver ψ P W V U f‖≤10*q^7 ∧ (_ → q^5*‖sumOver ψ P W V U f‖≤10*q^6*Real.sqrt q)
  constructor
  · have cap := cube_trivial ψ g P W V U (d 0) (d 3) (m 0) (m 3)
    exact (mul_le_mul_of_nonneg_left cap (pow_nonneg qp.le 5)).trans (by change q^5*q^2≤10*q^7;nlinarith [pow_nonneg qp.le 7])
  intro outside
  have off : z∉cubeSupport g := fun hx ↦ outside (cubeSupport_extend _ g z hx)
  have cap : ‖sumOver ψ P W V U f‖≤q*(3*Real.sqrt q+7) := by
    by_cases zero : gap P W V U=0
    swap
    · exact noncollinear_bound ψ nt odd p3 g P W V U (d 0) (d 3) (m 0) (m 3) ng zero
    by_cases hp : P=0
    · by_cases hw : W=0
      · exact False.elim (off (no_shift_mem g p V U d m hp py hw hz))
      · have nv : V=0 := (mul_eq_zero.mp (show V*W=0 from by simpa [gap,hp] using zero)).resolve_right hw
        change ‖sumOver ψ P W V U (exponent g P W (d 0) (d 3) (m 0) (m 3))‖≤_
        rw [hp,nv,stationary_empty,norm_zero];positivity
    · have active : quadraticFactor P W (correctedC g P W (d 0)) (d 3)≠0 := fun flat ↦ off (collinear_mem g p V U d m hp py hz zero flat)
      exact (collinear_nonconstant ψ nt odd g P W V U (d 0) (d 3) (m 0) (m 3) hp zero active).trans
        (mul_le_mul_of_nonneg_left (by linarith) qp.le)
  refine (mul_le_mul_of_nonneg_left cap (pow_nonneg qp.le 5)).trans ?_
  nlinarith [mul_nonneg (pow_nonneg qp.le 6) (sub_nonneg.mpr root)]

/-- Both zero and nonzero cubic coefficients have the same complete
table, with a uniform constant over the original finite field. -/
theorem split_cube_rows :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10),F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (g : k),
      (∀ a x,eval (e.symm (a,x)) F=dot a (values x)+g*(x 3)^3) → 3<Fintype.card k →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
        rows (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | values (e y).2≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C := by
  obtain ⟨c,cubes⟩ := cubeSupport_bounds
  obtain ⟨d,flat⟩ := flatSupport_bounds
  obtain ⟨C,B,pos,all⟩ := standard_rows_of_critical 10 (by norm_num) (max c d)
  refine ⟨C,B,pos,?_⟩
  intro k _ _ _ _ F hom e g form size ψ nt odd p3
  let Q : Poly k 4 := MvPolynomial.C g*MvPolynomial.X 3^3
  have hQ : Q.IsHomogeneous 3 := (isHomogeneous_X_pow 3 3).C_mul g
  have orig : ∀ a x,eval (e.symm (a,x)) F=dot a (values x)+eval x Q := by simpa [Q] using form
  by_cases ng : g=0
  · obtain ⟨cx,dim⟩ := flat (Alg k)
    apply all k F hom e Q hQ orig size ψ nt p3 _ (cx.enlarge (le_max_right ..)) dim
    have pure : ∀ a x,eval (e.symm (a,x)) F=dot a (values x) := by simpa [ng] using form
    intro h l V U py v
    have cap := critical_bounds F e pure ψ nt odd h l V U py v
    let q := residueSize k
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
    exact ⟨cap.1.trans (by change q^7≤10*q^7;linarith [pow_nonneg qp.le 7]),fun off ↦
      (cap.2 off).trans (by change q^6*(Real.sqrt q+5)≤10*q^6*Real.sqrt q
                            nlinarith [mul_nonneg (pow_nonneg qp.le 6) (sub_nonneg.mpr (Real.one_le_sqrt.mpr one)),
                              mul_nonneg (pow_nonneg qp.le 6) (Real.sqrt_nonneg q)])⟩
  · obtain ⟨cx,dim⟩ := cubes (Alg k) (algebraMap k (Alg k) g)
    exact all k F hom e Q hQ orig size ψ nt p3 _ (cx.enlarge (le_max_left ..)) dim (cubeControl F e g ng form ψ nt odd p3)

end DimensionGrowth.SixOutputCube
